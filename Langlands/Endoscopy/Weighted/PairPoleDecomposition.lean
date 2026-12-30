import Langlands.Endoscopy.Weighted.PairPoleTransport

/-! # The two kinds of fixed positions for an exceptional root pair -/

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


namespace LocalLieFamily.PairPositions

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {Z : ToralPoint D (SeparableClosure F)}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "BC" E => GroupScheme.baseChange (algebraBaseMap F E)
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "T₀" => MonoidHom.range (rationalPoints.map (j₀))
local notation "K₀" => A.levi.baseChangeUnramified.integralPoints
local notation "G₀" => rationalPoints (M₀)
local notation "Δ" => (inertiaFixedField F) ≃ₐ[F] (inertiaFixedField F)
local notation "α" => rationalConjugate F (inertiaFixedField F) C.M

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)

namespace PoleCoordinates
variable {P} (D₀ : P.PoleCoordinates)
local notation "d₀" => A.unramifiedCoroot D₀.maps D₀.lift
local notation "f₀" => P.positionFactor D₀.maps D₀.lift

private theorem fixed_of_coset (σ : Δ) {x y d : G₀} (h : x⁻¹ * y ∈ K₀)
    (hx : x⁻¹ * d * α σ x ∈ K₀) : y⁻¹ * d * α σ y ∈ K₀ := by
  have hσ : (α σ x)⁻¹ * α σ y ∈ K₀ := by
    rw [← map_inv, ← map_mul,
      A.levi.mem_baseChangeUnramified_integralPoints_rationalConjugate_iff]
    exact h
  rw [mul_assoc] at hx ⊢
  exact coset_trans (coset_symm h) (coset_trans hx (coset_mul_left d hσ))

include D₀ in
theorem mem_of_coset (c : LeviClasses (U.y b)) {x y : G₀} (hx : x ∈ P.positions c)
    (h : x⁻¹ * y ∈ K₀) : y ∈ P.positions c := by
  rw [D₀.mem_iff] at hx ⊢
  obtain ⟨⟨a, ha, s, hs, hk⟩, hf⟩ := hx
  exact ⟨⟨a, ha, s, hs, coset_trans hk h⟩, fun σ => fixed_of_coset σ h (hf σ)⟩

private theorem zero_coset (a : G₀) : a⁻¹ * (a * D₀.upper 0) ∈ K₀ := by
  rw [inv_mul_cancel_left, upper, A.unramifiedUpper_integral_iff _ _ D₀.integral,
    IntermediateField.coe_zero, AddValuation.map_zero]
  exact le_top

theorem torus_mem_iff (hu : ∀ x, Z x ∈ inertiaFixedField F)
    (c : LeviClasses (U.y b)) {a : G₀} (ha : a ∈ T₀) :
    a ∈ P.positions c ↔ ∀ σ : Δ, a⁻¹ * (P.offset c σ * P.act σ a * f₀ hu σ) ∈ K₀ := by
  rw [D₀.mem_iff, and_iff_right (show ∃ t ∈ T₀, ∃ s : L,
      0 ≤ ν (s : Ω) + 1 ∧ (t * D₀.upper s)⁻¹ * a ∈ K₀ from
    ⟨a, ha, 0, by rw [IntermediateField.coe_zero, AddValuation.map_zero, WithTop.top_add]; exact le_top,
      coset_symm (D₀.zero_coset a)⟩)]
  exact forall_congr' fun σ => D₀.translate_torus_iff hu c σ a a

theorem lower_mem_iff (c : LeviClasses (U.y b)) {a : G₀} (ha : a ∈ T₀) (s : PoleParameter F) :
    a * D₀.lower s ∈ P.positions c ↔ ∀ σ : Δ,
      (a * D₀.lower s)⁻¹ * positionDefect (P.change c) σ * α σ (a * D₀.lower s) ∈ K₀ := by
  rw [D₀.mem_iff]
  apply and_iff_right
  have hd := A.unramifiedDiag_torus D₀.maps D₀.lift s.unit
  exact ⟨a * (d₀ s.unit)⁻¹, (T₀).mul_mem ha ((T₀).inv_mem hd), s.unit.val,
    s.bound, coset_symm (D₀.lower_upper a s)⟩

/-- Fixed positions in the torus or the lower simple-pole chart. -/
def representatives (c : LeviClasses (U.y b)) : Set (G₀) :=
  {x | x ∈ P.positions c ∧ (x ∈ T₀ ∨ ∃ a ∈ T₀, ∃ s : PoleParameter F, x = a * D₀.lower s)}

/-- Each fixed position has a representative which is itself fixed modulo the
integral subgroup and is either toral or toral times a lower simple pole. -/
theorem cases_of_mem (c : LeviClasses (U.y b)) {w : G₀} (hw : w ∈ P.positions c) :
    ∃ a ∈ T₀, (a ∈ P.positions c ∧ a⁻¹ * w ∈ K₀) ∨
      ∃ s : PoleParameter F, a * D₀.lower s ∈ P.positions c ∧ (a * D₀.lower s)⁻¹ * w ∈ K₀ := by
  obtain ⟨a, ha, s, hs, hk⟩ := ((D₀.mem_iff c w).mp hw).1
  rcases PoleParameter.cases_of_bound hs with hi | ⟨t, rfl⟩
  · have h : a⁻¹ * (a * D₀.upper s) ∈ K₀ := by
      rwa [inv_mul_cancel_left, upper, A.unramifiedUpper_integral_iff _ _ D₀.integral]
    have he := coset_trans h hk
    exact ⟨a, ha, Or.inl ⟨D₀.mem_of_coset c hw (coset_symm he), he⟩⟩
  · have hd := A.unramifiedDiag_torus D₀.maps D₀.lift t.unit
    have he := coset_trans (coset_symm (D₀.upper_lower a t)) hk
    exact ⟨a * d₀ t.unit, (T₀).mul_mem ha hd,
      Or.inr ⟨t, D₀.mem_of_coset c hw (coset_symm he), he⟩⟩

theorem mem_iff_representative (c : LeviClasses (U.y b)) (w : G₀) :
    w ∈ P.positions c ↔ ∃ x ∈ D₀.representatives c, x⁻¹ * w ∈ K₀ := by
  constructor
  · intro hw
    obtain ⟨a, ha, ⟨hp, hk⟩ | ⟨s, hp, hk⟩⟩ := D₀.cases_of_mem c hw
    · exact ⟨a, ⟨hp, Or.inl ha⟩, hk⟩
    · exact ⟨a * D₀.lower s, ⟨hp, Or.inr ⟨a, ha, s, rfl⟩⟩, hk⟩
  · rintro ⟨x, ⟨hx, -⟩, hk⟩
    exact D₀.mem_of_coset c hx hk

/-- Necessary conditions on the class offset, separated by the exceptional coroot factor. -/
theorem support_cases (hu : ∀ x, Z x ∈ inertiaFixedField F) (hv : ν (Z (D.datum.root i)) = 1)
    (h : U.Normalized) (c : LeviClasses (U.y b)) (hc : c ∈ U.baseSupport h b) :
    ∃ a ∈ T₀, (∀ σ : Δ, a⁻¹ * (P.offset c σ * P.act σ a * f₀ hu σ) ∈ K₀) ∨
      (∀ σ : Δ, a⁻¹ * (P.offset c σ * P.act σ a) ∈ K₀) := by
  obtain ⟨w, hw⟩ := (P.support h c).mp hc
  obtain ⟨a, ha, htor | ⟨s, hs, -⟩⟩ := D₀.cases_of_mem c hw
  · exact ⟨a, ha, Or.inl ((D₀.torus_mem_iff hu c ha).mp htor.1)⟩
  · exact ⟨a, ha, Or.inr fun σ => D₀.integral_of_lower hu hv c σ ha s
      ((D₀.lower_mem_iff c ha s).mp hs σ)⟩

end PoleCoordinates
end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
