import Langlands.BruhatTits.IntegralModels.WeilLieCoordinatesBaseChange
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction

/-! # The Lie module of a congruence kernel in a multiplicative Weil restriction -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Langlands.BruhatTits.IntegralModels.WeilCongruence

variable (A : Type u) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
  {C : Type u} [CommRing C] [Algebra A C] [Module.Finite A C] [Module.Free A C]
  (J : Ideal C)

local notation "W" => WeilGm.groupScheme (CommRingCat.of A)
local notation "D" => pairs A J
local notation "q" => quotient A J
local notation "ι" => GroupScheme.kernelι (quotient A J)
local notation "TG" => Additive (lieKernel (group A J) A)
local notation "TD" => Additive (lieKernel (W D) A)

/-- The first coefficient of a tangent vector in the congruence kernel vanishes. -/
theorem first_lieCoefficient_inclusion (x : TG) :
    first A J (WeilGm.lieCoefficientEquiv A D (Lie.targetMapLinear ι A x)) = 0 := by
  let y := Lie.targetMapLinear ι A x
  rw [← WeilGm.lieCoefficientEquiv_coefficientMap A D (first A J) y]
  have h : Lie.targetMapLinear q A y = 0 := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact (GroupScheme.kernelPointsEquiv q _ x.toMul.val).property
  rw [h, (WeilGm.lieCoefficientEquiv A A).map_zero]

private def lieToIdeal : TG →ₗ[A] J.restrictScalars A :=
  (((second A J).toLinearMap.comp (WeilGm.lieCoefficientEquiv A D).toLinearMap).comp
    (Lie.targetMapLinear ι A)).codRestrict (J.restrictScalars A) fun x => by
      let d := WeilGm.lieCoefficientEquiv A D (Lie.targetMapLinear ι A x)
      change second A J d ∈ J
      have hd := (mem_pairs A J (d : A × C)).mp d.property
      change second A J d - algebraMap A C (first A J d) ∈ J at hd
      have hf : first A J d = 0 := first_lieCoefficient_inclusion A J x
      simpa only [hf, map_zero, sub_zero] using hd

private theorem lieToIdeal_bijective : Function.Bijective (lieToIdeal A J) := by
  constructor
  · intro x y h
    apply Lie.targetMapLinear_injective ι A
    apply (WeilGm.lieCoefficientEquiv A D).injective
    apply Subtype.ext
    apply Prod.ext
    · exact (first_lieCoefficient_inclusion A J x).trans
        (first_lieCoefficient_inclusion A J y).symm
    · exact congrArg Subtype.val h
  · intro j
    let d : D := ⟨(0, j.val), (mem_pairs A J _).mpr (by
      simpa only [map_zero, sub_zero] using (show j.val ∈ J from j.property))⟩
    let y : TD := (WeilGm.lieCoefficientEquiv A D).symm d
    have hy : WeilGm.lieCoefficientEquiv A D y = d :=
      (WeilGm.lieCoefficientEquiv A D).apply_symm_apply d
    have hq : Lie.targetMapLinear q A y = 0 := by
      apply (WeilGm.lieCoefficientEquiv A A).injective
      rw [WeilGm.lieCoefficientEquiv_coefficientMap A D (first A J), hy,
        (WeilGm.lieCoefficientEquiv A A).map_zero]
      rfl
    let k := GroupScheme.kernelPointsEquiv q ((algSpec (CommRingCat.of A)).obj
      (op (CommAlgCat.of (CommRingCat.of A) (DualNumber A))))
    let z : (((yonedaGrp.map q).app _).hom.ker) :=
      ⟨y.toMul.val, by
        change y.toMul.val ≫ (quotient A J).hom.hom = 1
        exact congrArg (fun X : Additive (lieKernel (W A) A) => X.toMul.val) hq⟩
    let x := k.symm z
    have hx : x ≫ (GroupScheme.kernelι q).hom.hom = y.toMul.val :=
      congrArg Subtype.val (k.apply_symm_apply z)
    have hred : Lie.reduction (W D) (x ≫ (GroupScheme.kernelι q).hom.hom) = 1 :=
      (congrArg (Lie.reduction (W D)) hx).trans y.toMul.property
    have hx₀ := mem_lieKernel_of_comp ι x hred
    let X : TG := Additive.ofMul ⟨x, hx₀⟩
    have hX : Lie.targetMapLinear ι A X = y := by
      apply Additive.toMul.injective
      exact Subtype.ext hx
    refine ⟨X, Subtype.ext ?_⟩
    change second A J (WeilGm.lieCoefficientEquiv A D (Lie.targetMapLinear ι A X)) = j.val
    rw [hX, hy]
    rfl

/-- The tangent module of the congruence kernel is the coefficient ideal. -/
def lieIdealEquiv : TG ≃ₗ[A] J.restrictScalars A :=
  LinearEquiv.ofBijective (lieToIdeal A J) (lieToIdeal_bijective A J)

/-- The second coefficient of the included tangent vector is its ideal coordinate. -/
theorem lieIdealEquiv_apply (x : TG) :
    (lieIdealEquiv A J x).val =
      WeilGm.lieCoefficientEquiv A C
        (Lie.targetMapLinear (ι ≫ coefficientMap (second A J)) A x) := by
  change second A J (WeilGm.lieCoefficientEquiv A D (Lie.targetMapLinear ι A x)) = _
  rw [← WeilGm.lieCoefficientEquiv_coefficientMap A D (second A J)]
  congr 1

variable (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
  (B : Type u) [CommRing B] [Algebra K B] [Module.Finite K B]
  (e : K ⊗[A] C ≃ₐ[K] B) (a : A) (ha : a ≠ 0) (hJ : algebraMap A C a ∈ J)

local notation "Wₖ" => WeilGm.groupScheme (CommRingCat.of K) B
local notation "M" => integralModel A K J B e a ha hJ

/-- The generic coefficient of an integral tangent vector is its scalar-extended
ideal coordinate. -/
theorem lieCoefficientEquiv_lieMap (X : IntegralModel.LieModule M) :
    WeilGm.lieCoefficientEquiv K B (GenericLie.equiv A Wₖ (IntegralModel.lieMap M X)) =
      e (1 ⊗ₜ (lieIdealEquiv A J X).val) := by
  have h := (toAmbient A K J B e a ha hJ).lieMap_naturality X
  rw [GenericLie.map_id] at h
  rw [← h, WeilGm.lieCoefficientEquiv_lieMap, lieIdealEquiv_apply]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- The Lie lattice in the generic Weil restriction has coefficient image `e(1 ⊗ J)`. -/
theorem mem_lieLattice_iff (Y : GenericLie A Wₖ) :
    Y ∈ IntegralModel.lieLattice M ↔
      ∃ j : C, j ∈ J ∧ WeilGm.lieCoefficientEquiv K B (GenericLie.equiv A Wₖ Y) =
        e (1 ⊗ₜ j) := by
  rw [IntegralModel.mem_lieLattice]
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨(lieIdealEquiv A J X).val, (lieIdealEquiv A J X).property,
      lieCoefficientEquiv_lieMap A J K B e a ha hJ X⟩
  · rintro ⟨j, hj, hY⟩
    let z : J.restrictScalars A := ⟨j, hj⟩
    let X := (lieIdealEquiv A J).symm z
    refine ⟨X, (GenericLie.equiv A Wₖ).injective
      ((WeilGm.lieCoefficientEquiv K B).injective ?_)⟩
    rw [lieCoefficientEquiv_lieMap A J K B e a ha hJ X,
      (lieIdealEquiv A J).apply_symm_apply z]
    exact hY.symm

end Langlands.BruhatTits.IntegralModels.WeilCongruence
