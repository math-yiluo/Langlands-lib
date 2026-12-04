import Langlands.Geometry.Building.KPMoyPrasadProductEquivarianceCases
import Langlands.Geometry.Building.KPMoyPrasadCongruenceExistenceProof
import Langlands.Geometry.Building.KPMoyPrasadCongruenceEquivarianceProof
import Langlands.Geometry.Building.KPMoyPrasadCongruenceProductAgreement
import Langlands.Geometry.Building.KPMoyPrasadCongruenceTorusAgreement

/-! # Product equivariance in the congruence range over the unramified field -/

noncomputable section


universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

private theorem integerShift_bounds {r s : ℝ≥0} (h : MoyPrasadCongruenceRange r s) :
    1 ≤ r ∧ s ≤ r + ⌊r⌋₊ := by
  obtain ⟨r₀, n, h₀, hn, rfl, hs⟩ := h
  have hn₁ : (1 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast Nat.succ_le_of_lt hn
  have hn₂ : (n : ℝ≥0) ≤ r₀ + n := by simp
  refine ⟨hn₁.trans hn₂, ?_⟩
  rw [Nat.floor_add_natCast bot_le, Nat.floor_eq_zero.mpr h₀, zero_add]
  simpa only [two_mul, add_assoc] using hs

namespace MaximalUnramified.BuildingData

set_option backward.isDefEq.respectTransparency false in
/-- In the congruence range the specification by torus and root restrictions gives
an admissible congruence homomorphism. -/
theorem IsMoyPrasadProductHom.isCongruenceHom
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
    {B : BuildingData F H} {hT : IsTorus B.centralizer.Z} {x : B.Apartment}
    {r s : ℝ≥0} {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)}
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (hRange : MoyPrasadCongruenceRange r s) :
    B.IsMoyPrasadCongruenceHom hT x φ := by
  obtain ⟨ψ, hψ, _⟩ := (moyPrasadCongruenceExistence.1 F H B hT x r s hrs hRange).2
  obtain ⟨D, _⟩ := hψ
  obtain ⟨hr₁, hs₁⟩ := integerShift_bounds hRange
  have he := moyPrasadWeaklyInducedTorusHom_eq_integerShift F (T := B.centralizerTorus hT)
    hT hr hrs hs hWeak hr₁ hs₁
  exact ⟨D, (hφ.eq_congruence D hr₁ hs₁ he).symm⟩

end MaximalUnramified.BuildingData

/-- In the congruence range the unramified product comparison is equivariant. -/
theorem unramifiedMoyPrasadProductCongruenceRange :
    UnramifiedMoyPrasadProductCongruenceRangeStatement.{u} := by
  intro F _ _ _ _ H _ B B' hT hT' hWeak hWeak' θ x x' hθ r s hr hrs hs hRange φ φ' hφ hφ'
  exact moyPrasadCongruenceEquivariance.1 F H B B' hT hT' θ x x' hθ r s hrs hRange φ φ'
    (hφ.isCongruenceHom hRange) (hφ'.isCongruenceHom hRange)

end Langlands.Geometry.Building
