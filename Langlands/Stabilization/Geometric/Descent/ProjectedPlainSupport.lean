import Langlands.Stabilization.Geometric.Descent.StableRowPartition
import Langlands.Stabilization.Geometric.Descent.CentralCovariance

/-! # Controlling the projected support by translated plain indices -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.CharacterReduction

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
    (X : CharacterReduction M V D A) {Y : StableSum W (X.fixed W.b) B}
    {O : Y.PlainOrbits} {L : O.Test V g}

/-- Discreteness of the entire plain residual support, without restriction
 to stable or admissible coordinates. -/
theorem discrete_plain (W : M.Resolved) (h : G.toMultipleGroup.IsQuasiSplit) :
    U.DiscreteIndices (Function.support ((X.plain W.b).bEll h)) := by
  let r := (X.plain W.b).residualCoordinates elliptic
  let J (p : (globalCharacter G).Part S) : Set D.ΔE := Sigma.mk p '' ↑(r p).support
  have hf (p) : (J p).Finite := (r p).support.finite_toSet.image _
  intro Z hZ
  have hl := ((W.supported ⟨_, X.src⟩).2 elliptic).2 Z hZ
  apply (hl.biUnion (fun p _ => hf p)).subset
  rintro ⟨p, i⟩ ⟨hi, hm⟩
  change r p i ≠ 0 at hi
  exact Set.mem_biUnion ⟨show r p ≠ 0 from fun hz => hi (by rw [hz]; rfl), hm⟩
    ⟨i, Finsupp.mem_support_iff.mpr hi, rfl⟩

/-- Finite projections of plain labels. The geometric condition concerns
 only the two loci and central changes of representatives. -/
structure LabelProjection (X : CharacterReduction M V D A) (Z : CentralTransfers M) where
  labels : D.ΔE → Finset A.ΔE
  reduce : ∀ H, T.Bounded H → ∃ J, U.Bounded J ∧
    ∀ b, D.admissibleΔE b → ∀ a ∈ labels b, ¬ Disjoint H (χ.locus S a.1) →
      ∃ t ∈ Z.shifts ⟨_, X.src⟩, a ∈ labels (t.basis.endoscopic b) ∧
        ¬ Disjoint J ((globalCharacter G).locus S (t.basis.endoscopic b).1)

variable {X} {Z : CentralTransfers M}

namespace LabelProjection

variable (π : X.LabelProjection Z) (W : M.Resolved) (h : G.toMultipleGroup.IsQuasiSplit)

/-- A single set of projected labels for all tests and translations. -/
def indices : Set A.ΔE := {a | ∃ b, D.admissibleΔE b ∧
  (X.plain W.b).bEll h b ≠ 0 ∧ a ∈ π.labels b}

theorem discrete (hM : M.Inputs) (hi : Z.InvariantForms W.b) :
    T.DiscreteIndices (π.indices W h) := by
  intro H hH
  obtain ⟨J, hJ, reduce⟩ := π.reduce H hH
  have hf := X.discrete_plain W h J hJ
  apply (hf.biUnion fun b _ => (π.labels b).finite_toSet).subset
  rintro a ⟨⟨b, hb, hn, ha⟩, hm⟩
  obtain ⟨t, ht, ha', hm'⟩ := reduce b hb a ha hm
  have he : (X.plain W.b).bEll h b = (X.plain W.b).bEll h (t.basis.endoscopic b) :=
    CentralTransfers.stable hM W.solves hi ht h b hb
  exact Set.mem_biUnion ⟨he.symm.trans_ne hn, hm'⟩ ha'

theorem mem_of_assignment {b : D.ΔE} {a : A.ΔE} {v : U.space}
    (hw : (globalCharacter G).WeylConstant S) (hv : v ∈ U.adm)
    (hb : b ∈ X.plainSupport W v) (ha : a ∈ π.labels b) : a ∈ π.indices W h := by
  have hn := (X.mem_plainSupport W v b).mp hb
  have had := (((localization D).2.2 hw).2.1 b).mpr
    (PeriodTransfers.allowed_of_eval hw (D.B b.1 b.2) hv (right_ne_zero_of_mul hn))
  exact ⟨b, had, left_ne_zero_of_mul hn, ha⟩

end LabelProjection

namespace Partition.ProjectedRows

variable {N : X.Partition R f L} {E : Set A.ΔE} (H : N.ProjectedRows E)
    (J : Set A.ΔE)

/-- Drop projected labels that never receive a contributing plain term.
 No control of their masses is needed. -/
def restrict (h : ∀ z, ∀ b ∈ N.labels z, N.index z b = none →
    (X.plain W.b).residualTerm elliptic (f z) b ≠ 0 →
    ∀ a, H.index z b = some a → a.val ∈ J) : N.ProjectedRows J := by
  let u := H.other.filter (· ∈ J)
  let up : ↥u → ↥H.other := fun a => ⟨a.val, (Finset.mem_filter.mp a.property).1⟩
  let pick : Option ↥H.other → Option ↥u := fun a => a.bind fun t =>
    if ht : t.val ∈ J then some ⟨t.val, Finset.mem_filter.mpr ⟨t.property, ht⟩⟩ else none
  have key (a : ↥u) (x : Option ↥H.other) : pick x = some a ↔ x = some (up a) := by
    constructor
    · intro he
      obtain ⟨t, ht, ht'⟩ := Option.bind_eq_some_iff.mp he
      rw [ht]
      split at ht'
      · have hval := congrArg (fun v : ↥u => v.val) (Option.some.inj ht')
        exact congrArg some (Subtype.ext hval)
      · contradiction
    · rintro rfl
      have ha : (up a).val ∈ J := (Finset.mem_filter.mp a.property).2
      simp only [pick, Option.bind_some, dite_eq_left ha]
      rfl
  refine {
    other := u
    different := fun he => H.different (Finset.mem_filter.mp he).1
    rows := fun a => H.rows (up a)
    support := fun a _ => (Finset.mem_filter.mp a.property).2
    index := fun z b => pick (H.index z b)
    unused := ?_
    grouped := ?_ }
  · intro z b hb hn he
    by_contra ht
    cases hi : H.index z b with
    | none => exact ht (H.unused z b hb hn hi)
    | some a =>
      let a' : ↥u := ⟨a.val, Finset.mem_filter.mpr ⟨a.property, h z b hb hn ht a hi⟩⟩
      have hfalse := he.symm.trans ((key a' _).mpr hi)
      contradiction
  · intro z a
    simpa only [key] using H.grouped z (up a)

end Partition.ProjectedRows

namespace LabelProjection

variable (π : X.LabelProjection Z) (P : PlainStableRows W (X.plain W.b))

/-- There is no bound on the masses in the grouping hypothesis. Only
 the assignments of labels that actually contribute must respect `π`. -/
def Respects (H : Grouping P L R f Set.univ) : Prop :=
  ∀ z, ∀ b ∈ X.plainSupport W (f z), H.main.index z b = none →
    ∀ a, H.index z b = some a → a.val ∈ π.labels b

def separated (O : Y.PlainOrbits) (R : QuotientChoices Q)
    (hM : M.Inputs) (hi : Z.InvariantForms W.b) (hp : P.Valid)
    (hsc : G.toMultipleGroup.SimplyConnectedDerived) (Ω : Set T.space)
    (lift : ∀ g ∈ Ω, g ∈ projectedTests (X.fixed W.b) e (π.indices W P.quasi) →
      ∃ f : normOne q.globalKernel S → U.space,
        Projects V (f 1) g ∧ (∀ z, PlainStableRows.Test D (f z)) ∧
        (∀ z x, (f z).val x = (f 1).val (shift z x)) ∧
        ∃ (L : O.Test V g) (H : Grouping P L R f Set.univ), π.Respects P H) :
    X.SeparatedExpansion O R Ω where
  indices := π.indices W P.quasi
  rows := {
    support := π.indices W P.quasi
    discrete := π.discrete W P.quasi hM hi
    group := by
      rintro g ⟨hg, ht⟩
      obtain ⟨f, hfg, hf, hs, L, H, ha⟩ := lift g hg ht
      refine ⟨f, hfg, fun z => (hf z).1, hs, L, H.main.partition hp hsc,
        ⟨(H.projectedRows hp hsc hf).restrict _ ?_⟩⟩
      intro z b hb hn _ a he
      exact π.mem_of_assignment W P.quasi P.weyl (hf z).1 hb (ha z b hb hn a he) }
  same := rfl

end LabelProjection
end Langlands.Stabilization.Geometric.Descent.CharacterReduction
