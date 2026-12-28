import Langlands.Stabilization.Geometric.Descent.ProjectedPlainSupport

/-! # Uniform outer support from the central period -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open TrivialQuotient CentralPeriod GeometricRange

attribute [local instance] CentralPeriod.localTopology CentralPeriod.topology CentralPeriod.localGroup

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {G : GlobalKGroup F}

/-- Reduce an open cover upstairs to finitely many sets modulo diagonal units. -/
theorem CentralPeriod.finite_mod_units {Z : GlobalCentralTorus G} {χ : Z.Character}
    (P : CentralPeriod χ S) (hc : CompactSpace P.space)
    (U : normOne Z S → Set (normOne Z S)) (ho : ∀ z, IsOpen (U z)) (hz : ∀ z, z ∈ U z) :
    ∃ s : Finset (normOne Z S), ∀ z, ∃ u ∈ s, ∃ w : P.units, P.diagonal w * z ∈ U u := by
  have hop : IsOpenMap P.point := QuotientGroup.isOpenMap_coe
  have hcov : Set.univ ⊆ ⋃ z, P.point '' U z := by
    intro t _
    obtain ⟨z, rfl⟩ := P.onto t
    exact Set.mem_iUnion.mpr ⟨z, z, hz z, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ (fun z => hop _ (ho z)) hcov
  refine ⟨s, fun z => ?_⟩
  obtain ⟨u, hu, y, hy, he⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (P.point z)))
  obtain ⟨w, hw⟩ := QuotientGroup.eq.mp he.symm
  exact ⟨u, hu, w, by rw [mul_comm, hw, mul_inv_cancel_left]; exact hy⟩

namespace CharacterReduction

variable {Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {K : Levels (G.component B.i).G} {hK : HyperspecialOutside S K}
    {hu : χ.TrivialOnBoundedOutside S} {m : (B.period hK hu).Volume} {V : LiftVolume m}
    {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {f : normOne q.globalKernel S → U.space} {g : T.space} {R : QuotientChoices Q}
    {X : CharacterReduction M V D A} {Y : StableSum W (X.fixed W.b) B}
    {O : Y.PlainOrbits} {L : O.Test V g} {Z : CentralTransfers M}

/-- The action of rational central units on a translated test family.
 Support control is local on the norm-one group. -/
structure UnitTranslations (X : CharacterReduction M V D A) (Z : CentralTransfers M)
    (f : normOne q.globalKernel S → U.space) where
  compact : CompactSpace (B.period hK hu).space
  adm : ∀ z, f z ∈ U.adm
  bounded : ∀ z, ∃ N, IsOpen N ∧ z ∈ N ∧ ∃ H, U.Bounded H ∧ ∀ t ∈ N, U.support (f t) ⊆ H
  act : (B.period hK hu).units → CentralShift ⟨G, globalTorus G, globalCharacter G, S, U, D⟩
  member : ∀ w, act w ∈ Z.shifts ⟨_, X.src⟩
  translates : ∀ w z, (act w).basis.test (f z) = f ((B.period hK hu).diagonal w * z)

namespace UnitTranslations

variable (J : X.UnitTranslations Z f) (hM : M.Inputs) (hi : Z.InvariantForms W.b)
    (P : PlainStableRows W (X.plain W.b))

include hM hi P in
theorem support_shift (w : (B.period hK hu).units) (z : normOne q.globalKernel S)
    {b : D.ΔE} (hb : b ∈ X.plainSupport W (f z)) :
    (J.act w).basis.endoscopic b ∈ X.plainSupport W (f ((B.period hK hu).diagonal w * z)) := by
  have hn := (X.mem_plainSupport W _ _).mp hb
  have hv : D.endoscopic b (f z) ≠ 0 := right_ne_zero_of_mul hn
  have had := (((localization D).2.2 P.weyl).2.1 b).mpr
    (PeriodTransfers.allowed_of_eval P.weyl (D.B b.1 b.2) (J.adm z) hv)
  have he : (X.plain W.b).bEll P.quasi b =
      (X.plain W.b).bEll P.quasi ((J.act w).basis.endoscopic b) :=
    CentralTransfers.stable hM W.solves hi (J.member w) P.quasi b had
  have ht : D.endoscopic ((J.act w).basis.endoscopic b) ((J.act w).basis.test (f z)) =
      D.endoscopic b (f z) := (J.act w).basis.extended b.1 b.2 (f z)
  rw [J.translates] at ht
  exact (X.mem_plainSupport W _ _).mpr
    (mul_ne_zero (he.symm.trans_ne (left_ne_zero_of_mul hn)) (ht.trans_ne hv))

include hM hi P in
/-- A finite-valued assignment invariant under the unit shifts has only
 finitely many values on the supports of all translates together. -/
theorem finite_image {I : Type*} (p : D.ΔE → Finset I)
    (hp : ∀ w b, p b ⊆ p ((J.act w).basis.endoscopic b)) :
    {a | ∃ z b, b ∈ X.plainSupport W (f z) ∧ a ∈ p b}.Finite := by
  choose N ho hz h using J.bounded
  choose H hH hsub using h
  obtain ⟨s, hs⟩ := (B.period hK hu).finite_mod_units J.compact N ho hz
  have hf (u) := X.discrete_plain W P.quasi (H u) (hH u)
  apply (s.finite_toSet.biUnion fun u _ =>
    (hf u).biUnion fun b _ => (p b).finite_toSet).subset
  rintro a ⟨z, b, hb, ha⟩
  obtain ⟨u, hu', w, hw⟩ := hs z
  have ht := (X.mem_plainSupport W _ _).mp (J.support_shift hM hi P w z hb)
  let c := (J.act w).basis.endoscopic b
  have hm : ¬ Disjoint (H u) ((globalCharacter G).locus S c.1) := by
    intro hd
    exact right_ne_zero_of_mul ht ((localization D).1 c.1 (D.B c.1 c.2)
      (f ((B.period hK hu).diagonal w * z)) (hd.mono_left (hsub u _ hw)))
  exact Set.mem_iUnion₂.mpr ⟨u, hu', Set.mem_iUnion₂.mpr ⟨c, ⟨left_ne_zero_of_mul ht, hm⟩, hp w b ha⟩⟩

variable {a : A.ΔE} {B' : StableBase A a}
    {K' : Levels (G.component B'.i).G} {hK' : HyperspecialOutside S K'}
    {m' : (B'.period hK' hu).Volume} {V' : LiftVolume m'}
    {Y' : StableSum W (X.fixed W.b) B'} {O' : Y'.PlainOrbits}

/-- Supply the finite bound for an outer block from a partial assignment of
 plain indices to rational stable classes. This also applies at another
 projected label with its own presentation of the period. -/
def block (L' : O'.Test V' g) (hr : Y'.QuotientComparison R)
    (s : normOne q.globalKernel S → Finset D.ΔE)
    (hs : ∀ z, s z ⊆ X.plainSupport W (f z))
    (p : D.ΔE → Option B'.Fibre)
    (hp : ∀ w b, p ((J.act w).basis.endoscopic b) = p b)
    (hn : ∀ z, ∀ b ∈ s z, ∀ d, p b = some d → (Y'.rep d).indicator ≠ 0)
    (hm : ∀ z d hd, ∃ σ : L'.Section d hd,
      Nonempty (P.MatchedRow σ R z (f z) ((s z).filter fun b => p b = some d)))
    (hM : M.Inputs) (hi : Z.InvariantForms W.b) :
    {H : P.Block L' R f s // ∀ z, ∀ b ∈ s z, (H.index z b).map Subtype.val = p b} := by
  have hf := J.finite_image hM hi P (fun b => (p b).toFinset)
    (fun w b => by rw [hp w b])
  have hfin : {d | ∃ z b, b ∈ s z ∧ p b = some d}.Finite := by
    apply hf.subset
    rintro d ⟨z, b, hb, he⟩
    exact ⟨z, b, hs z hb, by simp [he]⟩
  let t := hfin.toFinset
  let index (z : normOne q.globalKernel S) (b : D.ΔE) : Option ↥t :=
    (p b).bind fun d => if hd : d ∈ t then some ⟨d, hd⟩ else none
  have he (z) (b) (hb : b ∈ s z) : (index z b).map Subtype.val = p b := by
    unfold index
    cases h : p b with
    | none => rfl
    | some d =>
      have hd : d ∈ t := hfin.mem_toFinset.mpr ⟨z, b, hb, h⟩
      simp [hd]
  refine ⟨⟨hr, t, ?_, index, ?_⟩, he⟩
  · intro d
    obtain ⟨z, b, hb, he⟩ := hfin.mem_toFinset.mp d.property
    exact hn z b hb d.val he
  · intro z d hd
    have ht : ((s z).filter fun b => (index z b).map Subtype.val = some d) =
        (s z).filter fun b => p b = some d :=
      Finset.filter_congr fun b hb => by rw [he z b hb]
    rw [ht]
    exact hm z d hd

end UnitTranslations
end CharacterReduction
end Langlands.Stabilization.Geometric.Descent
