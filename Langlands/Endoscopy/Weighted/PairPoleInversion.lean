import Langlands.Endoscopy.Weighted.PairPoleResidue

/-! # Frobenius and inversion on the pole stratum -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MulAction Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable LocalModel
open GeometricLie PrimeDescent RationalLie SimultaneousTransfer StableOrbit
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000
open Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "L" => inertiaFixedField F

open GroupScheme.LocalSplitCell GroupScheme.LinkedRootParametrization Matrix
open scoped Classical

/-- Residue transformation for a Frobenius preserving or exchanging the roots. -/
def residueStep {k : Type*} [Field k] (q : ℕ) (fixed : Prop) (a x : k) : k :=
  if fixed then a * x ^ q else (a * x ^ q)⁻¹

private theorem diagonal_lower {k : Type*} [Field k] (z t : kˣ) :
    sl2Diag (z * t) * sl2Lower t.val =
      sl2Lower ((z * t)⁻¹ * z⁻¹).val * sl2Diag (z * t) := by
  let u := z * t
  apply Subtype.ext
  change !![u.val, 0; 0, (u⁻¹).val] * !![1, 0; t.val, 1] =
    !![1, 0; (u⁻¹ * z⁻¹).val, 1] * !![u.val, 0; 0, (u⁻¹).val]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_assoc, u]

namespace LocalLieFamily.PairPositions
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {Z : ToralPoint D (SeparableClosure F)}
local notation "K₀" => A.levi.baseChangeUnramified.integralPoints

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)

namespace PoleCoordinates
variable {P} (D₀ : P.PoleCoordinates)
local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "d₀" => A.unramifiedCoroot D₀.maps D₀.lift
local notation "φ" => positionFrobenius F
open PoleParameter

private theorem diagonal_lower_eq (z₀ : (L)ˣ) (hz : ν (z₀.val : Ω) = 1) (t : PoleParameter F) :
    d₀ (z₀ * t.unit) * D₀.lower t = D₀.lower (opposite z₀ hz t) * d₀ (z₀ * t.unit) := by
  apply towerPoint_injective (L) C.M
  change towerPoint Ω C.M (A.unramifiedDiag D₀.maps D₀.lift (z₀ * t.unit) * D₀.lower t) =
    towerPoint Ω C.M (D₀.lower (opposite z₀ hz t) * A.unramifiedDiag D₀.maps D₀.lift (z₀ * t.unit))
  rw [map_mul, map_mul, A.unramifiedDiag_spec, lower, lower, A.unramifiedLower_spec,
    A.unramifiedLower_spec, ← D₀.lift.binary_lower, ← D₀.lift.binary_lower,
    ← map_mul, ← map_mul, ← map_mul, ← map_mul, map_mul (Units.map _)]
  exact congrArg (overField Ω C.M) (congrArg (D₀.lift.binary D₀.maps)
    (diagonal_lower (Units.map (L).val.toMonoidHom z₀) (Units.map (L).val.toMonoidHom t.unit)))

theorem upper_opposite (z₀ : (L)ˣ) (hz : ν (z₀.val : Ω) = 1) (s t : PoleParameter F) :
    (D₀.lower s)⁻¹ * (d₀ z₀ * D₀.upper t.unit.val) ∈ K₀ ↔
      (D₀.lower s)⁻¹ * D₀.lower (opposite z₀ hz t) ∈ K₀ := by
  have h := D₀.upper_lower (d₀ z₀) t
  rw [← map_mul, D₀.diagonal_lower_eq z₀ hz] at h
  have hi : d₀ (z₀ * t.unit) ∈ K₀ :=
    A.unramifiedDiag_integral D₀.maps D₀.lift _ (normalized_ord z₀ hz t)
  rw [← mul_assoc, Subgroup.mul_mem_cancel_right _ hi] at h
  exact ⟨fun e => coset_trans e h, fun e => coset_trans e (coset_symm h)⟩

variable (hu : ∀ x, Z x ∈ inertiaFixedField F)
    (hv : LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (Z (D.datum.root i)) = 1)
local notation "res" => lead (P.rootUnit hu) (P.rootUnit_ord hu hv)
local notation "k₀" => IsLocalRing.ResidueField (fixedFieldIntegers F)

theorem fixedPoles_step {n : ℤ} (r : ToralPoint.RootSquare F Z i n) :
    ∃ a : k₀, a ≠ 0 ∧ ∀ s : PoleParameter F, s ∈ D₀.fixedPoles ↔
      res s = residueStep (Nat.card 𝓀[F]) (IsSquare r.value) a (res s) := by
  obtain ⟨c, hc, h⟩ := P.normalAct_lower D₀.maps D₀.lift hu D₀.integral (φ)
  obtain ⟨a, ha, he⟩ := lead_transport _ (P.rootUnit_ord hu hv) c hc
  have hf := (positionFrobenius_fixed_iff (P.rootUnit hu).val).trans (P.rootUnit_fixed_iff hu r)
  have hl (s t : PoleParameter F) : (D₀.lower s)⁻¹ * D₀.lower t ∈ K₀ ↔ res s = res t := by
    simpa only [one_mul] using (D₀.lower_fibre 1 s t).trans
      (lead_eq_iff _ (P.rootUnit_ord hu hv) s t).symm
  refine ⟨a, ha, fun s => ?_⟩
  have ht := D₀.translate_iff hu (U.distinguished b) (φ) 1 (D₀.lower s) (D₀.lower s)
  simp only [P.origin, P.offset_origin, map_one, one_mul] at ht
  rw [D₀.fixedPoles_iff, ht, show D₀.lower s = A.unramifiedLower D₀.maps D₀.lift s.unit.val
    from rfl, h, positionFactor, residueStep, ← he]
  by_cases hs : (φ) (P.rootUnit hu).val = (P.rootUnit hu).val
  · rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left (hf.mp hs), one_mul]
    exact hl s (s.transport (φ) c hc)
  · rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right (mt hf.mpr hs), ← lead_opposite]
    exact (D₀.upper_opposite _ (P.rootUnit_ord hu hv) s (s.transport (φ) c hc)).trans (hl s _)

end PoleCoordinates
end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
