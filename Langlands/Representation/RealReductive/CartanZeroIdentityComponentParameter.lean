import Langlands.Representation.RealReductive.CartanIdentityComponentRoots
import Langlands.Representation.RealReductive.CartanZeroDominantParameter
import Langlands.Representation.RealReductive.CartanZeroNondegenerateParameter

/-!
# Genuine differentials on the Cartan of the identity component of `⁰G`

Restriction and transport give the dominant, analytically integral shifted
parameters for the connected compact Cartan formulas. The resulting forms and
positive roots agree with the original ones on their common ambient vectors.
-/

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) (hI : R.IsInnerType) (h : LieSubalgebra ℝ R.lieAlgebra)

local notation "S" => R.zeroReductive hI
local notation "h₀" => R.zeroCartanSubalgebra hI h
local notation "t" => identityComponentCartanSubalgebra (S) h₀
local notation "U" => identityComponent (S)
local notation "e" => identityComponentCartanEquiv (S) h₀
local notation "F" => identityComponentCartanFormEquiv (S) h₀
local notation "res" => R.zeroCartanRootRestriction hI h

/-- Inclusion of the Cartan of the identity component of `⁰G` into the original Cartan. -/
def zeroCartanIdentityComponentInclusion : t →ₗ⁅ℝ⁆ h :=
  (R.zeroCartanInclusion hI h).comp (e).symm.toLieHom

/-- A Cartan form restricted to the Cartan of the identity component of `⁰G`. -/
def zeroCartanIdentityComponentRestriction (α : h →ₗ[ℝ] ℂ) : t →ₗ[ℝ] ℂ :=
  F (res α)

local notation "ι" => R.zeroCartanIdentityComponentInclusion hI h
local notation "restr" => R.zeroCartanIdentityComponentRestriction hI h

/-- The inclusion represents the same vector in the ambient algebra. -/
theorem coe_zeroCartanIdentityComponentInclusion (X : t) :
    ((ι X : R.lieAlgebra) : A) = ((X : (U).lieAlgebra) : A) := by
  obtain ⟨Y, rfl⟩ : ∃ Y, e Y = X := (e).surjective X
  change ((R.zeroCartanInclusion hI h ((e).symm (e Y)) : R.lieAlgebra) : A) = _
  rw [LieEquiv.symm_apply_apply]
  exact R.coe_zeroLieInclusion hI (Y : (S).lieAlgebra)

/-- The form on the smaller Cartan takes the original value on a common vector. -/
theorem zeroCartanIdentityComponentRestriction_apply_of_eq
    (α : h →ₗ[ℝ] ℂ) (X : t) (Y : h)
    (hXY : ((X : (U).lieAlgebra) : A) = ((Y : R.lieAlgebra) : A)) :
    restr α X = α Y := by
  have he : ι X = Y := Subtype.ext (Subtype.ext
    ((R.coe_zeroCartanIdentityComponentInclusion hI h X).trans hXY))
  change α (ι X) = α Y
  rw [he]

/-- Membership in the restricted set of forms is characterized by agreement on common vectors. -/
theorem mem_image_zeroCartanIdentityComponentRestriction_iff
    (Q : Finset (h →ₗ[ℝ] ℂ)) (β : t →ₗ[ℝ] ℂ) :
    β ∈ restr '' (Q : Set (h →ₗ[ℝ] ℂ)) ↔ ∃ α ∈ Q, ∀ (X : t) (Y : h),
      ((X : (U).lieAlgebra) : A) = ((Y : R.lieAlgebra) : A) → β X = α Y := by
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact ⟨α, hα, R.zeroCartanIdentityComponentRestriction_apply_of_eq hI h α⟩
  · rintro ⟨α, hα, he⟩
    refine ⟨α, hα, LinearMap.ext fun X => ?_⟩
    exact (he X (ι X) (R.coe_zeroCartanIdentityComponentInclusion hI h X).symm).symm

variable {h}

/-- A genuine differential without a negative Weyl stabilizer gives a dominant,
nondegenerate parameter on the identity component of `⁰G`, with analytically integral shift.
Its regularity is that of the original differential. -/
theorem exists_identityComponentZeroCartanParameter_of_isRhoCoverDifferential
    (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)
    {η : R.rhoCover h P →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter h P η)
    (hNo : ¬ R.HasNegativeRhoCoverWeylStabilizer h P η)
    {lam : h →ₗ[ℝ] ℂ} (hLam : R.IsRhoCoverDifferential h P η lam) :
    ∃ Q : Finset (h →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem h Q ∧
      let Δ := restr '' (Q : Set (h →ₗ[ℝ] ℂ))
      let lam₀ := restr lam
      (U).IsCompactCartan t ∧ (U).IsPositiveSystem t Δ ∧ (U).IsDominant t Δ lam₀ ∧
      (U).IsAnalyticallyIntegral t (lam₀ - rho Δ) ∧
      (U).IsNondegenerateParameter t lam₀ Δ ∧
      ((U).IsRegularParameter t lam₀ ↔ R.IsRegularParameter h lam) := by
  classical
  obtain ⟨X, Q, hX, hdom, hQ, hRoots, hInt⟩ :=
    R.exists_dominant_zeroCartan_of_isRhoCoverDifferential hI hR hh hP hη hLam
  let Δ₀ := (S).positiveRootsOf h₀ X
  have hImage : restr '' (Q : Set (h →ₗ[ℝ] ℂ)) = F '' Δ₀ := by
    change _ = F '' (S).positiveRootsOf h₀ X
    rw [← hRoots]
    simp only [zeroCartanPositiveSystem, Finset.coe_image, Set.image_image,
      zeroCartanIdentityComponentRestriction]
    rfl
  have hFinite : Δ₀.Finite := by
    change ((S).positiveRootsOf h₀ X).Finite
    rw [← hRoots]
    exact (R.zeroCartanPositiveSystem hI h Q).finite_toSet
  have hCartan := R.isCompactCartan_zeroCartanSubalgebra hI hh
  refine ⟨Q, hQ, ?_⟩
  dsimp only
  rw [hImage]
  refine ⟨(S).isCompactCartan_identityComponentCartanSubalgebra hCartan,
    (S).isPositiveSystem_identityComponentCartanFormEquiv ⟨X, hX, rfl⟩,
    (S).isDominant_identityComponentCartanFormEquiv hCartan.1 hdom, ?_,
    (S).isNondegenerateParameter_identityComponentCartanFormEquiv hCartan.1
      (R.isNondegenerateParameter_zeroCartan_of_no_negative_stabilizer hI hR hh hP hη hNo hLam Δ₀),
    ((S).isRegularParameter_identityComponentCartanFormEquiv_iff hCartan.1 (res lam)).trans
      (R.isRegularParameter_zeroCartanRootRestriction_iff hI hh.1.1 lam)⟩
  rw [(S).rho_identityComponentCartanFormEquiv hFinite]
  change (U).IsAnalyticallyIntegral t (F (res lam) - F (rho Δ₀))
  rw [← map_sub]
  exact (S).isAnalyticallyIntegral_identityComponentCartanSubalgebra hInt

end Langlands.RealReductive.RealReductiveGroup
