import Langlands.Endoscopy.Weighted.PairCorootTransport

/-! # A fixed torus position for the nonsquare coroot class -/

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
open GroupScheme.TorusPointsTensorGalois Langlands.Ngo.Nonstandard LocalDuality Representation
open scoped Classical
namespace LocalLieFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {Z : ToralPoint D (SeparableClosure F)}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)
variable {P} {d : ℝ} {n : ℤ}
open TwistedConjugacy ClassFieldTheory.Local
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
local notation "α" => rationalConjugate F (inertiaFixedField F) C.M
local notation "φ" => positionFrobenius F
local notation "Fr" => pairFrobenius F
local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "T₀" => MonoidHom.range (rationalPoints.map (j₀))

namespace PairPositions
open ScalarTorusCup
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "K₀" => A.levi.baseChangeUnramified.integralPoints

/-- The ground field uniformizer viewed in the inertia fixed field. -/
def uniformizerUnit (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : (inertiaFixedField F)ˣ :=
  Units.map (algebraMap F (inertiaFixedField F)).toMonoidHom (localUniformizer F)

theorem uniformizerUnit_ord : ν ((uniformizerUnit F).val : Ω) = 1 := by
  change ν (algebraMap F Ω (localUniformizer F : F)) = _
  rw [LocalField.algebraicExtensionAddValuation_base_unit, Plancherel.fieldOrderUnits_toAdd]
  change (((normalizedUnitOrder F (.ofMul (localUniformizer F)) : ℤ) : ℝ) : WithTop ℝ) = _
  rw [normalizedUnitOrder_localUniformizer, Int.cast_one, WithTop.coe_one]

namespace CentralizerChart
variable (B : P.CentralizerChart) (D₀ : P.PoleCoordinates)
local notation "a₀" => A.unramifiedCoroot D₀.maps D₀.lift

theorem positive_value :
    towerPoint Ω C.M (a₀ (uniformizerUnit F)) =
      B.g * (atUniformizer F B.T (B.datum.coroot P.a) ≫ B.j.hom.hom) * B.g⁻¹ := by
  have hc : cocharacterLattice.congr B.c (B.datum.coroot P.a) = C.P.rootDatum.coroot P.a :=
    (cocharacterLattice.congr B.c).apply_symm_apply _
  have h := B.conj.atUnit (B.datum.coroot P.a)
    (Units.map (algebraMap F Ω).toMonoidHom (localUniformizer F))
  rw [hc, ScalarPoints.atUnit_apply, ScalarPoints.atUnit_tensor] at h
  refine Eq.trans ?_ h
  change towerPoint Ω C.M (A.unramifiedDiag D₀.maps D₀.lift (uniformizerUnit F)) = _
  rw [A.unramifiedDiag_cartan, ← affineBaseChangeEquiv_comp_baseChange]
  rfl

theorem negative_value {x : rationalPoints M₀}
    (hx : towerPoint Ω C.M x = atUniformizer F B.T (-B.datum.coroot P.a) ≫ B.j.hom.hom) :
    P.g * x * P.g⁻¹ = (a₀ (uniformizerUnit F))⁻¹ := by
  rw [InertiaFixesCharacters.atUniformizer_neg] at hx
  let j := centralizerPoints Ω C.M (U.y b) B.j B.hj
  change _ = (j ((atUniformizer F B.T (B.datum.coroot P.a))⁻¹)).val at hx
  rw [map_inv, Subgroup.coe_inv] at hx
  apply towerPoint_injective (L) C.M
  rw [map_mul, map_mul, map_inv, map_inv, hx, ← B.aligned, B.positive_value D₀,
    mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
  rfl

theorem integral_defect (hu : ∀ x, Z x ∈ inertiaFixedField F)
    (hv : ν (Z (D.datum.root i)) = 1)
    (r : ToralPoint.RootSquare F Z i n) (hn : ¬ IsSquare r.value) :
    (a₀ (uniformizerUnit F))⁻¹ * positionDefect P.g (φ) ∈ K₀ := by
  have hφ := ((positionFrobenius_fixed_iff (P.rootUnit hu).val).trans
    (P.rootUnit_fixed_iff hu r)).not.mpr hn
  have hv' : ν (((uniformizerUnit F)⁻¹ * P.rootUnit hu).val : Ω) = 0 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, IntermediateField.coe_mul,
      IntermediateField.coe_inv, AddValuation.map_mul, AddValuation.map_inv,
      uniformizerUnit_ord, P.rootUnit_ord hu hv, ← WithTop.coe_one,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, neg_add_cancel,
      WithTop.coe_zero]
  have hg := P.normalPart_mem D₀.maps D₀.lift hu (φ)
  rw [normalPart, positionFactor, ite_eq_right hφ] at hg
  have he : a₀ ((uniformizerUnit F)⁻¹ * P.rootUnit hu) ∈ K₀ :=
    A.unramifiedDiag_integral D₀.maps D₀.lift _ hv'
  have h := (K₀).mul_mem he hg
  rwa [map_mul, map_inv, mul_assoc, mul_inv_cancel_left] at h

variable (hr : ∀ r ∈ S, ∀ s ∈ S, D.datum.reflectionPerm r s ∈ S)
    (ha : ∀ g, (ρ g).indexEquiv '' S = S)

include D₀ hr ha in
theorem mem_torusSupport (hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F))
    (hu : ∀ x, Z x ∈ inertiaFixedField F) (hv : ν (Z (D.datum.root i)) = 1)
    (ht : ToralPoint.OnePair F Z S i d)
    (r : ToralPoint.RootSquare F Z i n) (hn : ¬ IsSquare r.value)
    {c : LeviClasses (U.y b)} (hc : B.corootClass i 1 = B.index c) : c ∈ P.torusSupport := by
  obtain ⟨z, hi, hf, hz⟩ := B.coroot_cocycle hr ha hW hu ht r hn hc
  obtain ⟨t, ht', he⟩ := B.descend hi hz
  rw [hf] at he
  have hm := P.transportPosition_mem ht'
  refine ⟨_, hm, ?_, (position_frobenius_iff A.levi (P.change c) (P.transportPosition c t)).mp ?_⟩
  · rw [(P.mem_torus_iff _).mp ((T₀).inv_mem hm)]
    exact P.integral
  · rw [P.transportPosition_defect, B.negative_value D₀ he]
    exact integral_defect D₀ hu hv r hn

end CentralizerChart
end PairPositions
end LocalLieFamily
end Langlands.Endoscopy.Weighted
