import Langlands.Stabilization.Geometric.Descent.StableRowMatch
import Langlands.Stabilization.Geometric.Descent.DerivedProjection

/-! # Grouping translated plain labels by projected rows -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open TrivialQuotient CentralPeriod GeometricRange

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {K : Levels (G.component B.i).G} {hK : HyperspecialOutside S K}
    {hu : χ.TrivialOnBoundedOutside S} {m : (B.period hK hu).Volume} {V : LiftVolume m}
    {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {f : normOne q.globalKernel S → U.space} {g : T.space} {R : QuotientChoices Q}

namespace TrivialQuotient.PlainStableRows

variable {N : CoefficientFamilies.{0,0,0,0} D} {P : PlainStableRows W N}
    {C : CoefficientFamilies.{0,0,0,0} A} {Y : StableSum W C B} {O : Y.PlainOrbits}
    {L : O.Test V g} {s : normOne q.globalKernel S → Finset D.ΔE}

/-- Match a portion of each translated support to the entries over one
 projected stable label. The same finite bound on outer classes works for
 all translates. The supports and the matching of individual entries may vary. -/
structure Block (P : PlainStableRows W N) (L : O.Test V g) (R : QuotientChoices Q)
    (f : normOne q.globalKernel S → U.space) (s : normOne q.globalKernel S → Finset D.ΔE) where
  arithmetic : Y.QuotientComparison R
  active : Finset B.Fibre
  nonzero : ∀ d : ↥active, (Y.rep d.val).indicator ≠ 0
  index : normOne q.globalKernel S → D.ΔE → Option ↥active
  matched : ∀ z d hd, ∃ σ : L.Section d hd,
    Nonempty (P.MatchedRow σ R z (f z)
      ((s z).filter fun b => (index z b).map Subtype.val = some d))

namespace Block

variable (H : P.Block L R f s) (hp : P.Valid) (hsc : G.toMultipleGroup.SimplyConnectedDerived)

include hp hsc in
theorem row (z : normOne q.globalKernel S) (d : ↥H.active) :
    (∑ b ∈ (s z).filter (fun b => H.index z b = some d), N.residualTerm elliptic (f z) b) *
      weight (ζ := χ) z = L.row R d.val z := by
  obtain ⟨_, ⟨J⟩⟩ := H.matched z d.val (H.nonzero d)
  have he (b : D.ΔE) : (H.index z b).map Subtype.val = some d.val ↔ H.index z b = some d := by
    cases H.index z b with
    | none => simp
    | some i =>
      exact ⟨fun h => congrArg some (Subtype.ext (Option.some.inj h)),
        fun h => congrArg (fun t : ↥H.active => some t.val) (Option.some.inj h)⟩
  simpa only [he] using J.group hp hsc H.arithmetic

include hp hsc in
theorem outside (d : B.Fibre) (hd : d ∉ H.active) : L.row R d = 0 := by
  funext z
  by_cases hi : (Y.rep d).indicator ≠ 0
  · obtain ⟨_, ⟨J⟩⟩ := H.matched z d hi
    have hn (b : D.ΔE) : (H.index z b).map Subtype.val ≠ some d := by
      cases H.index z b with
      | none => simp
      | some i => exact fun he => hd ((Option.some.inj he : i.val = d) ▸ i.property)
    simpa [hn] using (J.group hp hsc H.arithmetic).symm
  · exact dite_eq_right hi

include H hp hsc in
theorem finite : (Function.support (L.row R)).Finite := by
  apply H.active.finite_toSet.subset
  intro d hd
  exact Classical.byContradiction fun hn => hd (H.outside hp hsc d hn)

include hp hsc in
theorem total (complete : ∀ z, ∀ b ∈ s z, H.index z b ≠ none) (z : normOne q.globalKernel S) :
    (∑ b ∈ s z, N.residualTerm elliptic (f z) b) * weight (ζ := χ) z =
      ∑ᶠ d, L.row R d z := by
  have hs : Function.support (fun d => L.row R d z) ⊆ ↑H.active := by
    intro d hd
    exact Classical.byContradiction fun hn => hd (congrFun (H.outside hp hsc d hn) z)
  have hn : (s z).filter (fun b => H.index z b = none) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun h => complete z b h.1 h.2
  rw [finsum_eq_sum_of_support_subset _ hs, ← Finset.sum_fiberwise (s z) (H.index z),
    Fintype.sum_option, hn, Finset.sum_empty, zero_add, Finset.sum_mul,
    ← Finset.sum_attach H.active (fun d => L.row R d z)]
  exact Finset.sum_congr rfl (fun d _ => H.row hp hsc z d)

end Block
end TrivialQuotient.PlainStableRows

namespace CharacterReduction

variable (X : CharacterReduction M V D A) {Y : StableSum W (X.fixed W.b) B}
    {O : Y.PlainOrbits} {L : O.Test V g}

/-- Exactly the nonzero extended residual terms at a plain test. -/
def plainSupport (W : M.Resolved) (v : U.space) : Finset D.ΔE :=
  let hs := ((W.supported ⟨_, X.src⟩).2 elliptic).1
  ((((geometricExpansion (X.plain W.b)).1 elliptic hs).2.2.2.1 v).2.2).toFinset

theorem mem_plainSupport (W : M.Resolved) (v : U.space) (b : D.ΔE) :
    b ∈ X.plainSupport W v ↔ (X.plain W.b).residualTerm elliptic v b ≠ 0 :=
  Set.Finite.mem_toFinset _

variable {X} (P : PlainStableRows W (X.plain W.b))

/-- Only the labels assigned to this projected base enter its rows. -/
abbrev MainBlock (P : PlainStableRows W (X.plain W.b)) (L : O.Test V g)
    (R : QuotientChoices Q) (f : normOne q.globalKernel S → U.space) :=
  P.Block L R f (fun z => X.plainSupport W (f z))

namespace MainBlock

variable {P} (H : MainBlock P L R f)

def partition (hp : P.Valid) (hsc : G.toMultipleGroup.SimplyConnectedDerived) :
    X.Partition R f L where
  active := H.active
  labels z := X.plainSupport W (f z)
  covers z b := (X.mem_plainSupport W (f z) b).mpr
  index := H.index
  row_eq := H.row hp hsc
  outside := H.outside hp hsc

end MainBlock

/-- Data over a different projected label. All plain labels sent here
 must be assigned to one of its outer classes. -/
structure OtherBlock (P : PlainStableRows W (X.plain W.b)) (R : QuotientChoices Q)
    (f : normOne q.globalKernel S → U.space) (g : T.space) (a : A.ΔE)
    (s : normOne q.globalKernel S → Finset D.ΔE) where
  base : StableBase A a
  level : Levels (G.component base.i).G
  good : HyperspecialOutside S level
  period : B.period hK hu = base.period good hu
  data : StableSum W (X.fixed W.b) base
  orbits : data.PlainOrbits
  test : orbits.Test (V.along period) g
  block : P.Block test R f s
  complete : ∀ z, ∀ b ∈ s z, block.index z b ≠ none

namespace OtherBlock

variable {P} {a : A.ΔE} {s : normOne q.globalKernel S → Finset D.ΔE}
    (J : OtherBlock P R f g a s)

def remainder (hp : P.Valid) (hsc : G.toMultipleGroup.SimplyConnectedDerived) :
    StableRemainder W (X.fixed W.b) V g R a where
  base := J.base
  level := J.level
  good := J.good
  period := J.period
  data := J.data
  orbits := J.orbits
  test := J.test
  finite := J.block.finite hp hsc

end OtherBlock

/-- One assignment of the plain support to the target and all the other
 projected labels at this test. The mass bound uses only the plain coefficients. -/
structure Grouping (P : PlainStableRows W (X.plain W.b)) (L : O.Test V g)
    (R : QuotientChoices Q) (f : normOne q.globalKernel S → U.space) (E : Set A.ΔE) where
  main : MainBlock P L R f
  other : Finset A.ΔE
  different : e ∉ other
  index : normOne q.globalKernel S → D.ΔE → Option ↥other
  assigned : ∀ z b (i : P.Terms b), P.summand b (f z) i ≠ 0 →
    main.index z b = none → index z b ≠ none
  rows : ∀ a : ↥other, OtherBlock P R f g a.val (fun z =>
    ((X.plainSupport W (f z)).filter (fun b => main.index z b = none)).filter
      (fun b => index z b = some a))
  support : ∀ a, (∑ᶠ d, (rows a).orbits.summand R d) ≠ 0 → a.val ∈ E

namespace Grouping

variable {P} {E : Set A.ΔE} (H : Grouping P L R f E)

def projectedRows (hp : P.Valid) (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (hf : ∀ z, PlainStableRows.Test D (f z)) : (H.main.partition hp hsc).ProjectedRows E where
  other := H.other
  different := H.different
  rows a := (H.rows a).remainder hp hsc
  support := H.support
  index := H.index
  unused := by
    intro z b _ hn he
    by_contra hb
    obtain ⟨ha, t, ht, _⟩ := PlainStableRows.from_support hp hsc (hf z) hb
    exact H.assigned z b ⟨⟨ha⟩, t⟩ (ht.symm.trans_ne hb) hn he
  grouped z a := (H.rows a).block.total hp hsc (H.rows a).complete z

end Grouping

/-- Build the expansion only where simultaneous separation is required.
 Each lift is tested on the plain extended basis, including the unstable
 central coordinates. -/
def separatedOfGrouping (O : Y.PlainOrbits) (R : QuotientChoices Q)
    (hp : P.Valid) (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (Ω : Set T.space) (E : Set A.ΔE) (he : T.DiscreteIndices E)
    (lift : ∀ g ∈ Ω, g ∈ projectedTests (X.fixed W.b) e E →
      ∃ f : normOne q.globalKernel S → U.space,
        Projects V (f 1) g ∧ (∀ z, PlainStableRows.Test D (f z)) ∧
        (∀ z x, (f z).val x = (f 1).val (shift z x)) ∧
        ∃ L : O.Test V g, Nonempty (Grouping P L R f E)) :
    X.SeparatedExpansion O R Ω where
  indices := E
  rows := {
    support := E
    discrete := he
    group := by
      rintro g ⟨hg, ht⟩
      obtain ⟨f, hfg, hf, hs, L, ⟨H⟩⟩ := lift g hg ht
      exact ⟨f, hfg, fun z => (hf z).1, hs, L, H.main.partition hp hsc,
        ⟨H.projectedRows hp hsc hf⟩⟩ }
  same := rfl

end CharacterReduction
end Langlands.Stabilization.Geometric.Descent
