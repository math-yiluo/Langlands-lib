import Langlands.Representation.RealReductive.CuspidalStagesConstruction
import Langlands.Representation.RealReductive.ParabolicLeviRestrictionInduction
import Langlands.Representation.RealReductive.ParabolicRefinementStructureProof

/-! # Vogan's unitary stage for a weakly negative exponent -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open private negRealDual negRealDual_spec from
  Langlands.Representation.RealReductive.CuspidalStagesConstruction
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R) (ν : P.ComplexDual)

/-- The chosen zero Levi as an embedded real reductive subgroup. -/
def zeroLeviRealization : RealReductiveSubgroup R P.zeroLeviSubgroup where
  group := P.zeroLevi
  toUnits_eq := MonoidHom.ext fun _ => rfl
  dagger_eq := P.zeroLevi_dagger
  lie_le := fun _ h => (P.mem_zeroLevi_lieAlgebra.mp h).choose

theorem isZeroLeviRealization_zeroLeviRealization : P.IsZeroLeviRealization P.zeroLeviRealization := by
  change P.zeroLevi.lieAlgebra = _
  ext x
  rw [P.mem_zeroLevi_lieAlgebra]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.prop, hy⟩

private theorem zeroLevi_inf_nilradical (T : ParabolicPair P.zeroLevi) :
    T.nilradical = (P.refinement T).nilradical ⊓ P.zeroLevi.lieAlgebra.toSubmodule := by
  have hT : T.nilradical ≤ P.zeroLevi.lieAlgebra.toSubmodule :=
    iSup₂_le fun _ _ _ h => (T.mem_rootSpace.mp h).1
  have hd : Disjoint P.zeroLevi.lieAlgebra.toSubmodule P.nilradical := by
    refine ((P.iSupIndep_rootSpace) 0).mono ?_ ?_
    · intro X hX
      have h := (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hX).1
      refine P.mem_rootSpace.mpr ⟨h.1, fun H => ?_⟩
      rw [← (h.2 H H.2).eq, sub_self, LinearMap.zero_apply, zero_smul]
    · exact iSup₂_le fun α hα => le_iSup₂ (f := fun α (_ : α ≠ 0) => P.rootSpace α) α hα.1.1
  rw [P.refinement_nilradical T]
  refine le_antisymm (le_inf le_sup_left hT) ?_
  rintro x ⟨h, hx⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp h
  have hzero := (Submodule.disjoint_def.mp hd) (x := z)
    (by simpa only [add_sub_cancel_left] using
      P.zeroLevi.lieAlgebra.toSubmodule.sub_mem hx (hT hy)) hz
  rw [hzero, add_zero]
  exact hy

local notation "B" => P.negRealParabolic ν
local notation "hle" => And.left (negRealParabolic_spec P ν)
local notation "T" => zeroLeviParabolic (B) P (hle)

variable (hn : ∀ α ∈ P.positiveRoots, ∀ H, P.IsTraceDual α H → (ν H).re ≤ 0)

include hn in
theorem negRealParabolic_closed (α : Module.Dual ℝ P.splitPart) (ha : α ∈ P.positiveRoots) :
    0 ≤ α (Submodule.inclusion (hle) (B).regularElement) := by
  obtain ⟨X, hx⟩ := P.exists_isTraceDual_of_linearForm α
  change 0 ≤ α (negRealDual P ν)
  rw [← hx, traceForm_comm, negRealDual_spec P]
  exact neg_nonneg.mpr (hn α ha X hx)

include hn in
private theorem negRealParabolic_contains : P.inductionSubgroup ≤ (B).inductionSubgroup := by
  have he := (B).refinement_zeroLeviParabolic_nilradical P (hle) (P.negRealParabolic_closed ν hn)
  have hs : P.nilradicalSubgroup = ((B).refinement (T)).nilradicalSubgroup := by
    unfold nilradicalSubgroup
    rw [he]
  refine sup_le ((P.negRealParabolic_spec ν).2.1.trans (B).leviSubgroup_le_inductionSubgroup) ?_
  intro g hg
  rw [hs] at hg
  change g ∈ (((B).refinement (T)).nilradicalSubgroup : Set G) at hg
  rw [(B).refinement_nilradicalSubgroup (T)] at hg
  obtain ⟨_, ⟨x, _, rfl⟩, y, hy, rfl⟩ := hg
  exact (B).inductionSubgroup.mul_mem ((B).zeroLeviSubgroup_le_inductionSubgroup x.prop)
    ((B).nilradicalSubgroup_le_inductionSubgroup hy)

/-- Restrict the original pair to the zero Levi of the parabolic defined by
the negative real exponent. Its inner exponent is purely imaginary. -/
def unitaryStageOfNonpositive (hn : ∀ α ∈ P.positiveRoots, ∀ H, P.IsTraceDual α H → (ν H).re ≤ 0) :
    VoganUnitaryStage P ν where
  outer := B
  outerSplit_le := hle
  outerRegular := negRealDual_spec P ν
  outerContains := P.negRealParabolic_contains ν hn
  zeroLevi := (B).zeroLeviRealization
  zeroLevi_realizes := (B).isZeroLeviRealization_zeroLeviRealization
  inner := T
  innerSplit := by
    change P.splitPart ⊓ LinearMap.ker (B).splitProj = P.splitPart ⊓ (B).zeroLevi.lieAlgebra.toSubmodule
    refine le_antisymm (le_inf inf_le_left (T).splitPart_le) (le_inf inf_le_left ?_)
    exact fun _ h => ((B).mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp h.2).2
  innerNilradical := by
    have h := (B).zeroLevi_inf_nilradical (T)
    rw [(B).refinement_zeroLeviParabolic_nilradical P (hle) (P.negRealParabolic_closed ν hn)] at h
    exact h
  innerZeroLevi := by
    exact ((B).refinement_zeroLeviSubgroup_eq_map (T)).symm.trans
      (zeroLeviSubgroup_eq_of_splitPart_eq ((B).refinement_zeroLeviParabolic_splitPart P (hle)))

local notation "D" => P.unitaryStageOfNonpositive ν hn

theorem unitaryStageOfNonpositive_imaginary (X : (D).inner.splitPart) :
    ((D).innerExponent X).re = 0 := by
  have hx := (B).mem_zeroLevi_lieAlgebra.mp ((T).splitPart_le X.prop)
  obtain ⟨h, hm⟩ := hx
  have hz := ((B).mem_zeroLeviLieAlgebra _).mp hm _ (B).regular_mem
  change (ν ⟨X, X.prop.1⟩).re = 0
  rw [← neg_eq_zero, ← negRealDual_spec P, traceForm_comm]
  exact hz.2

include hn in
set_option maxHeartbeats 800000 in
theorem unitaryStageOfNonpositive_equivalence (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) :
    let I := (D).inner.normalizedInduction ((D).inducingRepresentation σ) (D).innerExponent
    (P.normalizedInduction σ ν).IsEquivalent ((D).outer.normalizedInduction I (D).outerExponent) := by
  obtain ⟨e, he⟩ := (B).exists_zeroLeviParabolicInductionEquivalence P (hle) σ ν
    (P.negRealParabolic_closed ν hn)
  exact ⟨e.toContinuousLinearEquiv, he⟩

end Langlands.RealReductive.ParabolicPair
