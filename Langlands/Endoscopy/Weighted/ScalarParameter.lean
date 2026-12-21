import Langlands.Endoscopy.Weighted.UnramifiedStage
import Langlands.Endoscopy.Weighted.ScalarToralChart
import Langlands.Endoscopy.Weighted.RootInduction
import Langlands.Endoscopy.Weighted.ParameterRestriction
import Langlands.Geometry.Building.TameDescent.MaximalUnramifiedOrder
import Langlands.Algebra.BrauerComparison.SeparableRestriction
import Langlands.Galois.RestrictedRamification.ClosureChange

/-! # Scalar extension of the splitting quotient and regular parameters -/

noncomputable section
universe u v

namespace Langlands.Endoscopy.Weighted.PrimeDescent.UnramifiedStage
open Nonstandard LocalGalois.Separable LocalField

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  (P : UnramifiedStage F)
  [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]

local notation "Ω" => SeparableClosure F
local notation "L" => SeparableClosure P.K

/-- The identification of closures over the upper field, viewed over the base. -/
def closureEquiv : Ω ≃ₐ[F] L := (intermediateSepClosureEquiv F P.K).restrictScalars F

theorem restriction_continuous : Continuous (scalarRestriction P.closureEquiv) :=
  (Galois.continuous_autCongr P.closureEquiv.symm).comp
    (BrauerComparison.krullRestrictScalars F P.K L).continuous

theorem restriction_inertia (τ : Gal(L/P.K)) (hτ : τ ∈ separableInertia P.K) :
    scalarRestriction P.closureEquiv τ ∈ separableInertia F := by
  rw [← fixingSubgroup_inertiaFixedField, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  apply P.closureEquiv.injective
  rw [scalarRestriction_apply]
  have hx' : P.closureEquiv x ∈ inertiaFixedField P.K :=
    (inertiaFixedFieldMap F P.K (intermediateSepClosureEquiv F P.K) ⟨x, hx⟩).property
  exact (mem_inertiaFixedField_iff P.K _).mp hx' τ hτ

variable (π : UnramifiedQuotient F Γ) (hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ])

/-- Restrict the projection to the upper absolute Galois group. -/
def quotient (hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ]) : UnramifiedQuotient P.K Γ where
  proj := π.proj.comp (scalarRestriction P.closureEquiv)
  surj γ := by
    obtain ⟨σ, rfl⟩ := π.surj γ
    obtain ⟨τ, hτ⟩ := scalarRestriction_pow P.closureEquiv σ
    refine ⟨τ, ?_⟩
    rw [MonoidHom.comp_apply, hτ, map_pow, pow_eq_pow_of_modEq hn pow_card_eq_one', pow_one]
  open_ker := π.open_ker.preimage P.restriction_continuous
  inertia := fun τ hτ => π.inertia (P.restriction_inertia τ hτ)

theorem quotient_proj (τ : Gal(L/P.K)) :
    (P.quotient π hn).proj τ = π.proj (scalarRestriction P.closureEquiv τ) := rfl

theorem quotient_compatible (τ : Gal(L/P.K)) :
    ∃ σ : Gal(Ω/F), (∀ x, τ (P.closureEquiv x) = P.closureEquiv (σ x)) ∧
      (P.quotient π hn).proj τ = π.proj σ :=
  ⟨_, fun x => (scalarRestriction_apply P.closureEquiv τ x).symm, rfl⟩

/-- The change of coefficients on toral Lie vectors. -/
def values : Ω →ₗ[ℤ] L :=
  P.closureEquiv.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap

theorem integral_value (x : Ω) :
    0 ≤ algebraicExtensionAddValuation P.K L (P.values x) ↔
      0 ≤ algebraicExtensionAddValuation F Ω x := by
  let j := intermediateSepClosureEquiv F P.K
  have h (a b : Ω) : algebraicExtensionAddValuation P.K L (j a) ≤
      algebraicExtensionAddValuation P.K L (j b) ↔ algebraicExtensionAddValuation F Ω a ≤
      algebraicExtensionAddValuation F Ω b := by
    simp only [algebraicExtensionAddValuation, logAdditiveValuation_le_iff]
    exact Geometry.Building.MaximalUnramified.sepClosureValuation_le_iff F P.K j b a
  have h' := h 1 x
  rw [map_one, AddValuation.map_one, AddValuation.map_one] at h'
  exact h'

variable {π} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}

private theorem orbit_iff {X Y : ToralPoint D Ω} :
    toralOrbit S (P.values.comp X) = toralOrbit S (P.values.comp Y) ↔
      toralOrbit S X = toralOrbit S Y := by
  rw [toralOrbit_eq_iff, toralOrbit_eq_iff]
  constructor
  · rintro ⟨w, hw, he⟩
    exact ⟨w, hw, LinearMap.ext fun x => P.closureEquiv.injective (LinearMap.congr_fun he x)⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩

/-- Extend a regular parameter using the same orbit of the Levi Weyl group. -/
def parameter (b : RegularParameter π ρ S) : RegularParameter (P.quotient π hn) ρ S := by
  let X := b.property.1.choose
  have hx : toralOrbit S X = b.val := b.property.1.choose_spec.1
  refine ⟨toralOrbit S (P.values.comp X), ⟨_, rfl, ?_⟩, ?_⟩
  · exact fun i => (map_ne_zero P.closureEquiv).mpr (b.property.1.choose_spec.2 i)
  intro τ Y hy
  let Z := P.closureEquiv.symm.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap.comp Y
  have hz : P.values.comp Z = Y := LinearMap.ext fun x => P.closureEquiv.apply_symm_apply (Y x)
  rw [← hz] at hy ⊢
  have hz' := (P.orbit_iff.mp hy).trans hx
  let δ := scalarRestriction P.closureEquiv τ
  have he : changePoint (ρ ((P.quotient π hn).proj τ)).weightEquiv (galoisValues τ)
      (P.values.comp Z) = P.values.comp (changePoint (ρ (π.proj δ)).weightEquiv
        (galoisValues δ) Z) :=
    LinearMap.ext fun x => (scalarRestriction_apply P.closureEquiv τ
      (Z ((ρ (π.proj δ)).weightEquiv.symm x))).symm
  rw [he, P.orbit_iff]
  exact (b.property.2 δ Z hz').trans hx.symm

theorem parameter_rep {b : RegularParameter π ρ S} {X : ToralPoint D Ω}
    (hx : toralOrbit S X = b.val) :
    toralOrbit S (P.values.comp X) = (P.parameter hn b).val :=
  P.orbit_iff.mpr (hx.trans b.property.1.choose_spec.1.symm)

theorem parameter_integral_iff (b : RegularParameter π ρ S) :
    (P.parameter hn b).Integral ↔ b.Integral := by
  obtain ⟨X, hx, _⟩ := b.property.1
  rw [RegularParameter.integral_iff _ (P.parameter_rep hn hx), b.integral_iff hx]
  exact forall_congr' fun x => P.integral_value (X x)

theorem parameter_image (E : RootInduction ρ σ S M) (b : RegularParameter π ρ S) :
    P.parameter hn (E.image b) = E.image (P.parameter hn b) := by
  obtain ⟨X, hx, _⟩ := b.property.1
  exact Subtype.ext ((P.parameter_rep hn (E.projects b X hx)).symm.trans
    (E.projects _ _ (P.parameter_rep hn hx)))

theorem parameter_restrict {H : BasedDatum} {η : Γ →* H.datum.Aut} {T : Set H.I}
    (R : ParameterRestriction ρ η S T) (b : RegularParameter π ρ S) :
    P.parameter hn (R.map b) = R.map (P.parameter hn b) := by
  obtain ⟨X, hx, _⟩ := b.property.1
  exact Subtype.ext ((P.parameter_rep hn (R.map_rep hx)).symm.trans
    (R.map_rep (P.parameter_rep hn hx)))

end Langlands.Endoscopy.Weighted.PrimeDescent.UnramifiedStage
