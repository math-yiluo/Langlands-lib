import Langlands.Representation.RealReductive.CartanZeroIdentityComponentParameter
import Langlands.Representation.RealReductive.EllipticCartanPrescribedNumerator

/-! # The compact Cartan formula for restricted parameters -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Mapping a Cartan by the forward Lie equivalence to the identity component
agrees with taking its inverse image under the inverse equivalence. -/
theorem identityComponentCartan_eq_identityComponentCartanSubalgebra
    (R : RealReductiveGroup A G) (t : LieSubalgebra ℝ R.lieAlgebra) :
    R.identityComponentCartan t = R.identityComponentCartanSubalgebra t := by
  ext X
  change R.identityComponentLieAlgEquiv X ∈ t ↔
    ∃ Y ∈ t, R.lieEquivToIdentityComponent Y = X
  constructor
  · intro hX
    exact ⟨R.identityComponentLieAlgEquiv X, hX, Subtype.ext rfl⟩
  · rintro ⟨Y, hY, hYX⟩
    have he : Y = R.identityComponentLieAlgEquiv X :=
      Subtype.ext (congrArg (fun Z : R.identityComponent.lieAlgebra => (Z : A)) hYX)
    exact he ▸ hY

variable (R : RealReductiveGroup A G) (hI : R.IsInnerType) (h : LieSubalgebra ℝ R.lieAlgebra)

local notation "R₀" => R.zeroReductive hI
local notation "S" => identityComponent R₀
local notation "t₀" => R.zeroCartanSubalgebra hI h
local notation "t₁" => identityComponentCartanSubalgebra R₀ t₀
local notation "t₂" => identityComponentCartan R₀ t₀
local notation "restr" => R.zeroCartanIdentityComponentRestriction hI h
local notation "res" => R.cartanIdentityComponentRootRestriction hI h

/-- The compact Cartan formula of the identity component for the restrictions of
an ambient parameter and ambient positive system. -/
def HasRestrictedCompactCartanCharacterFormula
    (lam : h →ₗ[ℝ] ℂ) (Q : Finset (h →ₗ[ℝ] ℂ)) (Θ : (S).zeroGroup → ℂ) : Prop :=
  (S).IsCompactCartanCharacterFormula t₁ (restr lam) (restr '' (Q : Set (h →ₗ[ℝ] ℂ))) Θ

private theorem transport_compactCartanFormula
    {t t' : LieSubalgebra ℝ (S).lieAlgebra} (ht : t = t')
    (r : (h →ₗ[ℝ] ℂ) → (t →ₗ[ℝ] ℂ)) (r' : (h →ₗ[ℝ] ℂ) → (t' →ₗ[ℝ] ℂ))
    (hr : ∀ α (x : t) (y : t'), (x : (S).lieAlgebra) = y → r α x = r' α y)
    {lam : h →ₗ[ℝ] ℂ} {Q : Set (h →ₗ[ℝ] ℂ)} {Θ : (S).zeroGroup → ℂ}
    (hf : (S).IsCompactCartanCharacterFormula t (r lam) (r '' Q) Θ) :
    (S).IsCompactCartanCharacterFormula t' (r' lam) (r' '' Q) Θ := by
  subst t'
  have hr' : r = r' := funext fun α => LinearMap.ext fun X => hr α X X rfl
  exact hr' ▸ hf

/-- The restricted compact Cartan formula gives the prescribed numerator for the
same genuine differential on the ambient ρ-cover. -/
theorem hasPrescribedIdentityComponentCartanNumerator_of_restrictedFormula
    (hc : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan h)
    {P Q : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)
    (hQ : R.IsCartanPositiveSystem h Q) {η : R.rhoCover h P →* ℂˣ}
    (hη : R.IsGenuineRhoCoverCharacter h P η)
    {lam : h →ₗ[ℝ] ℂ} (hLam : R.IsRhoCoverDifferential h P η lam)
    {Θ : (S).zeroGroup → ℂ} (hf : R.HasRestrictedCompactCartanCharacterFormula hI h lam Q Θ) :
    HasPrescribedIdentityComponentCartanNumerator hc hell hP Θ η := by
  have ht := (R₀).identityComponentCartan_eq_identityComponentCartanSubalgebra t₀
  have hr (α : h →ₗ[ℝ] ℂ) (X : t₁) (Y : t₂) (hXY : (X : (S).lieAlgebra) = Y) :
      restr α X = res α Y := by
    rw [cartanIdentityComponentRootRestriction_apply]
    apply R.zeroCartanIdentityComponentRestriction_apply_of_eq
    change ((X : (S).lieAlgebra) : A) =
      ((R.zeroLieInclusion hI ((R₀).cartanEquivFromIdentityComponent t₀ Y : (R₀).lieAlgebra)) :
        A)
    rw [R.coe_zeroLieInclusion]
    exact congrArg (fun Z : (S).lieAlgebra => (Z : A)) hXY
  exact hasPrescribedIdentityComponentCartanNumerator_of_compactCartanFormula hc hell hP hQ hη hLam
    (transport_compactCartanFormula R hI h ht.symm restr res hr hf)

end Langlands.RealReductive.RealReductiveGroup
