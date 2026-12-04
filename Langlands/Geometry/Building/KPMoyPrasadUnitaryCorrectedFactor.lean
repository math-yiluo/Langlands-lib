import Langlands.Geometry.Building.KPMoyPrasadMultipliableProduct
import Langlands.Geometry.Building.KPMoyPrasadUnitaryChart

/-! # The ordinary factor of the corrected unitary coordinate -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable
open SU3Root

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

namespace Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  {B : MaximalUnramified.BuildingData F H} {a : B.IndivisibleRoot}
  (Q : ValuedUnitaryHeisenbergCoordinates B a.1)

/-- Let `p = (u, v)` have coordinate point in the depth-`r` block and let `p₀ = (0, v - λ u σ(u))`
be its central correction. Then the coordinate point of `p p₀⁻¹` lies in `U_{a,x,r}`. -/
theorem corrected_factor_mem (hQ : Q.IsMoyPrasadChart)
    (ha : 2 • a.1.val ∈ relativeRoots B.i) (x : B.Apartment) (r : ℝ≥0)
    (p p₀ : rationalParameters Q.coords.base Q.coords.extension) (hp₀ : p₀.first = 0)
    (hv₀ : p₀.second = p.second - Q.coords.normalizedValuation_isRamified.traceOneMax *
      p.first * conjugation Q.coords.base Q.coords.extension p.first)
    (hp : rationalPoints.map Q.coords.inclusion (Q.parameterPoint p) ∈
      B.apartment.filtrationBlock x (fun _ => (r : ℝ)) a.1) :
    rationalPoints.map Q.coords.inclusion (Q.parameterPoint (p * p₀⁻¹)) ∈
      B.filtration x a.1.val r := by
  let P := Q.coords
  let u := P.latticeDepth x r
  let v := 2 * P.latticeDepth x ((r : ℝ) / 2)
  let hω := P.normalizedValuation_isRamified
  have hmap := P.blockModel_integralPoints_map hQ.1 ha x r
  have hm : Q.parameterPoint p ∈ (P.blockModel x r).integralPoints := by
    have hmono : Mono P.inclusion.hom.hom := P.isRootSubgroup.1
    have he := (Set.ext_iff.mp hmap _).mpr hp
    obtain ⟨z, hz, hz'⟩ := he
    exact ((cancel_mono P.inclusion.hom.hom).mp hz') ▸ hz
  have hp' : p ∈ hω.filtrationProduct u v := by
    have h := (P.mem_blockModel_integralPoints_iff x r (Q.parameterPoint p)).mp hm
    change P.pointsEquiv (P.pointsEquiv.symm p) ∈ hω.filtrationProduct u v at h
    rwa [MulEquiv.apply_symm_apply] at h
  obtain ⟨q, hq, z, hz, _, hqz⟩ := (hω.mem_filtrationProduct_iff u v p).mp hp'
  have hfirst : p.first = q.first := by rw [← hqz, Parameters.first_mul, hz, add_zero]
  have hu : (u : WithTop ℝ) ≤ P.normalizedValuation p.first := by
    rw [hfirst]
    exact hω.le_omega_of_le_omega_second q.equation u hq
  have hsec : (p * p₀⁻¹).second = hω.traceOneMax * (p.first *
      conjugation P.base P.extension p.first) := by
    have hz' : conjugation P.base P.extension p₀.second = -p₀.second := by
      have he := p₀.equation
      change p₀.second + conjugation P.base P.extension p₀.second =
        p₀.first * conjugation P.base P.extension p₀.first at he
      rw [hp₀, zero_mul] at he
      exact eq_neg_of_add_eq_zero_right he
    simp only [Parameters.second_mul, Parameters.second_inv, Parameters.first_inv, hp₀,
      neg_zero, map_zero, mul_zero, add_zero]
    change p.second + conjugation P.base P.extension p₀.second = _
    rw [hz', hv₀]
    ring
  refine KPApartmentData.mem_filtration.mpr ⟨(P.isRootSubgroup.pointsEquiv _ _).property, ?_⟩
  apply (P.le_val_map_inclusion_iff x r _).mpr
  change _ ≤ P.normalizedValuation (P.pointsEquiv (P.pointsEquiv.symm (p * p₀⁻¹))).second
  rw [MulEquiv.apply_symm_apply, hsec]
  exact hω.le_omega_traceOneMax_mul u hu

end Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates
