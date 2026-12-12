import Langlands.Algebra.ReductiveInvariantForm
import Langlands.Algebra.ReductiveLieEquivFixedSubalgebra
import Langlands.Representation.Archimedean.HarishChandraExponentialFixedSpace
import Langlands.Representation.Archimedean.HarishChandraUnimodular

/-! # Invariant forms on the fixed Lie algebra of a split group element -/

open LieAlgebra LieSubalgebra Module
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "Z" => (center ℝ 𝔤 : Submodule ℝ 𝔤)
local notation "Fixed(" a ")" => realAdjointFixedSubalgebra I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)

private theorem hasCentralRadical_of_harishChandraClass (hclass : IsHarishChandraClass (G := G) I) :
    HasCentralRadical ℝ 𝔤 :=
  (hasCentralRadical_iff ℝ 𝔤).mpr hclass.1

/-- The Killing form supplemented by a coordinate pairing on the center. -/
def harishChandraInvariantForm (hclass : IsHarishChandraClass (G := G) I) :
    LinearMap.BilinForm ℝ 𝔤 :=
  letI : HasCentralRadical ℝ 𝔤 := hasCentralRadical_of_harishChandraClass I hclass
  reductiveInvariantForm (Module.finBasis ℝ Z)

theorem harishChandraInvariantForm_isSymm (hclass : IsHarishChandraClass (G := G) I) :
    (harishChandraInvariantForm I hclass).IsSymm := by
  let : HasCentralRadical ℝ 𝔤 := hasCentralRadical_of_harishChandraClass I hclass
  exact reductiveInvariantForm_isSymm (Module.finBasis ℝ Z)

theorem harishChandraInvariantForm_nondegenerate (hclass : IsHarishChandraClass (G := G) I) :
    (harishChandraInvariantForm I hclass).Nondegenerate := by
  let : HasCentralRadical ℝ 𝔤 := hasCentralRadical_of_harishChandraClass I hclass
  exact reductiveInvariantForm_nondegenerate (Module.finBasis ℝ Z)

theorem harishChandraInvariantForm_apply_lie (hclass : IsHarishChandraClass (G := G) I)
    (x y z : 𝔤) :
    harishChandraInvariantForm I hclass ⁅x, y⁆ z = harishChandraInvariantForm I hclass x ⁅y, z⁆ := by
  let : HasCentralRadical ℝ 𝔤 := hasCentralRadical_of_harishChandraClass I hclass
  have hproj (u v : 𝔤) : centerDerivedProjection (k := ℝ) ⁅u, v⁆ = 0 := by
    rw [centerDerivedProjection_apply_eq_zero_iff, coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨u, v, rfl⟩
  simp only [harishChandraInvariantForm, reductiveInvariantForm_apply, hproj, map_zero,
    Finsupp.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  exact LieModule.traceForm_apply_lie_apply ℝ 𝔤 𝔤 x y z

theorem harishChandraInvariantForm_apply_adjoint (hclass : IsHarishChandraClass (G := G) I)
    (g : G) (x y : 𝔤) :
    harishChandraInvariantForm I hclass (groupTangentConjugation I g x) (groupTangentConjugation I g y) =
      harishChandraInvariantForm I hclass x y := by
  let : HasCentralRadical ℝ 𝔤 := hasCentralRadical_of_harishChandraClass I hclass
  exact reductiveInvariantForm_apply_equiv (Module.finBasis ℝ Z) (groupTangentConjugationLieEquiv I g)
    (groupTangentConjugation_eq_self_of_mem_center I hclass.2.2.1 g) x y

private theorem isCompl_adjoint_fixed (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) :
    IsCompl (LinearMap.range ((groupTangentConjugationLieEquiv I a).toLinearMap - 1))
      (lieEquivFixedSubalgebra (groupTangentConjugationLieEquiv I a)).toSubmodule := by
  have hD : (groupTangentConjugationLieEquiv I a).toLinearMap - 1 = conjugationDifference I a⁻¹ := by
    unfold conjugationDifference
    rw [inv_inv]
    rfl
  change IsCompl (LinearMap.range ((groupTangentConjugationLieEquiv I a).toLinearMap - 1))
    (LinearMap.ker ((groupTangentConjugationLieEquiv I a).toLinearMap - 1))
  rwa [hD, range_conjugationDifference_inv I a, ker_conjugationDifference_inv I a]

/-- The fixed Lie algebra of a split element has nondegenerate Killing form on its central quotient. -/
theorem isKilling_realAdjointFixedSubalgebra_centerQuotient
    (hclass : IsHarishChandraClass (G := G) I)
    (a : G) (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) :
    IsKilling ℝ (Fixed(a) ⧸ center ℝ Fixed(a)) := by
  let : IsKilling ℝ (𝔤 ⧸ center ℝ 𝔤) := isKilling_centerQuotient hclass.1
  exact isKilling_lieEquivFixedSubalgebra_centerQuotient (groupTangentConjugationLieEquiv I a)
    (isCompl_adjoint_fixed I a ha)

/-- Restriction of the invariant pairing to the fixed Lie algebra. -/
def harishChandraFixedInvariantForm (hclass : IsHarishChandraClass (G := G) I) (a : G) :
    LinearMap.BilinForm ℝ Fixed(a) :=
  (harishChandraInvariantForm I hclass).restrict (Fixed(a)).toSubmodule

theorem harishChandraFixedInvariantForm_nondegenerate (hclass : IsHarishChandraClass (G := G) I)
    (a : G) (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) :
    (harishChandraFixedInvariantForm I hclass a).Nondegenerate :=
  nondegenerate_restrict_lieEquivFixedSubalgebra (groupTangentConjugationLieEquiv I a)
    (harishChandraInvariantForm I hclass) (harishChandraInvariantForm_apply_adjoint I hclass a)
    (harishChandraInvariantForm_nondegenerate I hclass) (isCompl_adjoint_fixed I a ha)

theorem harishChandraFixedInvariantForm_isSymm (hclass : IsHarishChandraClass (G := G) I) (a : G) :
    (harishChandraFixedInvariantForm I hclass a).IsSymm :=
  ⟨fun x y => (harishChandraInvariantForm_isSymm I hclass).eq (x : 𝔤) (y : 𝔤)⟩

theorem harishChandraFixedInvariantForm_apply_lie (hclass : IsHarishChandraClass (G := G) I)
    (a : G) (x y z : Fixed(a)) :
    harishChandraFixedInvariantForm I hclass a ⁅x, y⁆ z =
      harishChandraFixedInvariantForm I hclass a x ⁅y, z⁆ :=
  harishChandraInvariantForm_apply_lie I hclass (x : 𝔤) (y : 𝔤) (z : 𝔤)

theorem harishChandraInvariantForm_fixed_orbit (hclass : IsHarishChandraClass (G := G) I)
    (a : G) (x : Fixed(a)) {y : 𝔤} (hy : y ∈ Orbit(a)) :
    harishChandraInvariantForm I hclass (x : 𝔤) y = 0 := by
  let e := groupTangentConjugationLieEquiv I a
  have hy' : y ∈ LinearMap.range (e.toLinearMap - 1) := by
    have hD : e.toLinearMap - 1 = conjugationDifference I a⁻¹ := by
      unfold conjugationDifference
      rw [inv_inv]
      rfl
    rwa [hD, range_conjugationDifference_inv I a]
  exact bilinForm_lieEquivFixed_range_zero e (harishChandraInvariantForm I hclass)
    (harishChandraInvariantForm_apply_adjoint I hclass a) x hy'

end Langlands.Archimedean
