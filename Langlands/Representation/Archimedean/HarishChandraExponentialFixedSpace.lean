import Langlands.Analysis.SplitExponentialFixedSpace
import Langlands.Geometry.Manifold.AdjointOneParameterExponential
import Langlands.Representation.Archimedean.RegularAdjointFixedPolynomial
import Mathlib.Algebra.Lie.EngelSubalgebra

/-! # Generalized fixed dimensions on a translated exponential slice -/

noncomputable section

open Filter LieAlgebra LieSubalgebra Module NormedSpace
open Langlands.Analysis Langlands.Geometry.Manifold
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G

/-- The real Lie subalgebra fixed by the adjoint action of a group element. -/
def realAdjointFixedSubalgebra (a : G) : LieSubalgebra ℝ 𝔤 where
  toSubmodule := LinearMap.ker ((groupTangentConjugation I a).toLinearMap - 1)
  lie_mem' := by
    intro x y hx hy
    change groupTangentConjugation I a x - x = 0 at hx
    change groupTangentConjugation I a y - y = 0 at hy
    change groupTangentConjugation I a ⁅x, y⁆ - ⁅x, y⁆ = 0
    rw [groupTangentConjugation_lie I a, sub_eq_zero.mp hx, sub_eq_zero.mp hy, sub_self]

local notation "Z(" a ")" => (realAdjointFixedSubalgebra I a)

/-- Translate the time-one value of the one-parameter subgroup of a fixed
direction by the base element. -/
def translatedCentralizerExponential (a : G) (X : Z(a)) : G :=
  a * boundarylessOneParameterSubgroup (X : 𝔤) (Multiplicative.ofAdd 1)

omit [I.Boundaryless] [T2Space G] in
private theorem fixed_inter_engel_eq_map (a : G) (X : Z(a)) :
    (Z(a)).toSubmodule ⊓ Module.End.maxGenEigenspace (ad ℝ 𝔤 (X : 𝔤)) 0 =
      ((engel ℝ X).map (Z(a)).incl).toSubmodule := by
  let A := ad ℝ 𝔤 (X : 𝔤)
  let B := ad ℝ Z(a) X
  have hpow (n : ℕ) (y : Z(a)) : ((B ^ n) y : 𝔤) = (A ^ n) (y : 𝔤) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change ⁅(X : 𝔤), ((B ^ n) y : 𝔤)⁆ = ⁅(X : 𝔤), (A ^ n) (y : 𝔤)⁆
      rw [ih]
  ext y
  constructor
  · rintro ⟨hyZ, hy⟩
    let z : Z(a) := ⟨y, hyZ⟩
    have hy' : y ∈ engel ℝ (X : 𝔤) := hy
    obtain ⟨n, hn⟩ := (mem_engel_iff ℝ (X : 𝔤) y).mp hy'
    refine ⟨z, (mem_engel_iff ℝ X z).mpr ⟨n, Subtype.ext ?_⟩, rfl⟩
    exact (hpow n z).trans hn
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.property, ?_⟩
    change (z : 𝔤) ∈ engel ℝ (X : 𝔤)
    obtain ⟨n, hn⟩ := (mem_engel_iff ℝ X z).mp hz
    exact (mem_engel_iff ℝ (X : 𝔤) (z : 𝔤)).mpr
      ⟨n, (hpow n z).symm.trans (congrArg (fun x : Z(a) ↦ (x : 𝔤)) hn)⟩

/-- On a sufficiently small translated exponential slice through a split
element, the generalized adjoint fixed dimension is the Engel dimension
of the slice parameter in the fixed Lie algebra. -/
theorem eventually_adjointGeneralizedFixedDimension_translatedCentralizerExponential
    (a : G) (ha : IsCompl (LinearMap.range (conjugationDifference I a))
      (LinearMap.ker (conjugationDifference I a))) :
    ∀ᶠ X : Z(a) in 𝓝 0,
      adjointGeneralizedFixedDimension I (translatedCentralizerExponential I a X) =
        finrank ℝ (engel ℝ X) := by
  let A : E →L[ℝ] E := groupTangentConjugation I a
  let B : Z(a) →L[ℝ] E →L[ℝ] E :=
    (continuousLieAdjoint (G := G) I).comp (Z(a)).toSubmodule.subtypeL
  have hD : (A - 1).toLinearMap = conjugationDifference I a⁻¹ := by
    unfold A conjugationDifference
    rw [inv_inv]
    rfl
  have hA : IsCompl (LinearMap.range (A - 1).toLinearMap) (LinearMap.ker (A - 1).toLinearMap) := by
    rw [hD, range_conjugationDifference_inv, ker_conjugationDifference_inv]
    exact ha
  have hB : Tendsto B (𝓝 0) (𝓝 0) := by
    have hc : Tendsto B (𝓝 0) (𝓝 (B 0)) := B.continuous.continuousAt
    rwa [map_zero] at hc
  filter_upwards [hB.eventually (eventually_maxGenEigenspace_mul_exp_one_eq A hA)] with X hX
  have hAX : Commute A (B X) := by
    apply ContinuousLinearMap.ext
    intro y
    change groupTangentConjugation I a (continuousLieAdjoint (G := G) I (X : 𝔤) y) =
      continuousLieAdjoint (G := G) I (X : 𝔤) (groupTangentConjugation I a y)
    have hfix : groupTangentConjugation I a (X : 𝔤) = (X : 𝔤) :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp X.property)
    rw [continuousLieAdjoint_apply, groupTangentConjugation_lie I a, hfix, continuousLieAdjoint_apply]
  have hShift : groupTangentConjugation I (translatedCentralizerExponential I a X) =
      A * exp (B X) := by
    rw [translatedCentralizerExponential, groupTangentConjugation_mul,
      groupTangentConjugation_boundarylessOneParameterSubgroup I, one_smul]
    rfl
  have hAd : (B X).toLinearMap = ad ℝ 𝔤 (X : 𝔤) :=
    LinearMap.ext fun y ↦ continuousLieAdjoint_apply I (X : 𝔤) y
  change finrank ℝ (Module.End.maxGenEigenspace
    (ContinuousLinearMap.toLinearMap (show E →L[ℝ] E from
      groupTangentConjugation I (translatedCentralizerExponential I a X))) 1) = _
  rw [hShift, hX hAX, hAd]
  change finrank ℝ ((Z(a)).toSubmodule ⊓ Module.End.maxGenEigenspace (ad ℝ 𝔤 (X : 𝔤)) 0 :
    Submodule ℝ 𝔤) = _
  rw [fixed_inter_engel_eq_map I a X]
  exact (LieSubalgebra.equivMapOfInjective (f := (Z(a)).incl) (K := engel ℝ X)
    Subtype.val_injective).toLinearEquiv.finrank_eq.symm

end Langlands.Archimedean
