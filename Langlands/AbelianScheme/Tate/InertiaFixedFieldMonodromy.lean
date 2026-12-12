import Langlands.AbelianScheme.StrictHenselianSemiabelianEchelonTwoProof
import Langlands.AbelianScheme.StrictHenselianToricAugmentation
import Langlands.AbelianScheme.Tate.PrimeMonodromyBaseChange
import Langlands.AbelianScheme.Tate.PrimeUnipotentInertia
import Langlands.Galois.Local.InertiaFixedFieldStrictTrait
import Langlands.LinearAlgebra.ActionAugmentationRange

/-! # Tate monodromy over the fixed field of local inertia -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing ValuativeRel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.LocalGalois.SepClosed
open scoped Padic

namespace Langlands.AbelianScheme.Tate.PrimeAdic

variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] [IsAlgClosed Ω]

local notation "E" => absoluteInertiaFixedField K Ω
local notation "b" => Spec.algebraMap K E
local notation "t" => Spec.algebraMap E Ω
local notation "s" => t ≫ b

/-- Local inertia on the finite étale fibres of the field at the composite geometric point
through its inertia fixed field. -/
def inertiaGenericPointAction :
    absoluteInertia K Ω →* FundamentalGroup s (geometricFiberFinite s) :=
  inertiaFieldPointAction K Ω (𝟙 _) (by
    rw [Category.comp_id, fieldGeometricPoint_comp K E Ω]) (geometricFiberFinite s)

/-- The generic-point inertia action is continuous for the subgroup topology. -/
theorem continuous_inertiaGenericPointAction : Continuous (inertiaGenericPointAction K Ω) :=
  continuous_inertiaFieldPointAction K Ω (𝟙 _) _ (geometricFiberFinite s)

local notation "φ" =>
  fundamentalGroupMap b t s rfl (geometricFiberFinite t) (geometricFiberFinite s)

/-- The strict-trait generic fundamental group and local inertia have the same image. -/
theorem inertiaGenericPointAction_range : (inertiaGenericPointAction K Ω).range = (φ).range := by
  have hs : Spec.algebraMap K Ω ≫ 𝟙 _ = s := by
    rw [Category.comp_id, fieldGeometricPoint_comp K E Ω]
  unfold inertiaGenericPointAction
  simpa only [Category.comp_id] using
    inertiaFieldPointRange K Ω _ (𝟙 _) s hs (geometricFiberFinite s) (geometricFiberFinite t)

variable (A : AbelianScheme (Spec (.of K))) (ℓ : ℕ) [Fact ℓ.Prime]
  (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of K), ⊤)))
  (hu' : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of (absoluteInertiaFixedField K Ω)), ⊤)))

local notation "Aₑ" => Functor.obj (AbelianScheme.baseChange b) A
local notation "q" => rationalBaseChange b A (Over.mk t) ℓ
local notation "ρ" => rationalMonodromyRepresentation s
  (geometricFiberFinite s) torsionFiniteEtale A ℓ hu
local notation "ρₑ" => rationalMonodromyRepresentation t
  (geometricFiberFinite t) torsionFiniteEtale Aₑ ℓ hu'

/-- The Tate base change equivalence carries the strict-trait augmentation onto the
augmentation for local inertia. -/
theorem map_inertiaFixedFieldAugmentation :
    (LinearAlgebra.actionAugmentationSubmodule ρₑ).map (q).toLinearMap =
      LinearAlgebra.actionAugmentationSubmodule ((ρ).comp (inertiaGenericPointAction K Ω)) := by
  have hrange (g : FundamentalGroup t (geometricFiberFinite t)) (σ : absoluteInertia K Ω)
      (hg : φ g = inertiaGenericPointAction K Ω σ) :
      (LinearMap.range ((ρₑ g).toLinearMap - 1)).map (q).toLinearMap =
        LinearMap.range ((ρ (inertiaGenericPointAction K Ω σ)).toLinearMap - 1) := by
    have hsub (x : Rational Aₑ (Over.mk t) ℓ) :
        q (((ρₑ g).toLinearMap - 1) x) =
          ((ρ (inertiaGenericPointAction K Ω σ)).toLinearMap - 1) (q x) := by
      have hx : q (ρₑ g x) = ρ (φ g) (q x) :=
        rationalBaseChange_monodromy b t (geometricFiberFinite t) (geometricFiberFinite s)
          torsionFiniteEtale A ℓ hu hu' g x
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearEquiv.coe_coe]
      rw [hx, hg]
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨q x, (hsub x).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := (q).surjective x
      exact ⟨_, ⟨x, rfl⟩, hsub x⟩
  simp only [LinearAlgebra.actionAugmentationSubmodule, Submodule.map_iSup, MonoidHom.comp_apply]
  apply le_antisymm
  · refine iSup_le fun g => ?_
    have hg : φ g ∈ (inertiaGenericPointAction K Ω).range :=
      (inertiaGenericPointAction_range K Ω).symm ▸ ⟨g, rfl⟩
    obtain ⟨σ, hσ⟩ := hg
    rw [hrange g σ hσ.symm]
    exact le_iSup (fun τ : absoluteInertia K Ω =>
      LinearMap.range ((ρ (inertiaGenericPointAction K Ω τ)).toLinearMap - 1)) σ
  · refine iSup_le fun σ => ?_
    have hσ : inertiaGenericPointAction K Ω σ ∈ (φ).range :=
      inertiaGenericPointAction_range K Ω ▸ ⟨σ, rfl⟩
    obtain ⟨g, hg⟩ := hσ
    rw [← hrange g σ hg]
    exact le_iSup (fun g : FundamentalGroup t (geometricFiberFinite t) =>
      (LinearMap.range ((ρₑ g).toLinearMap - 1)).map (q).toLinearMap) g

section StrictTrait

local notation "W" => absoluteInertiaFixedFieldIntegers K Ω

variable [IsDiscreteValuationRing (absoluteInertiaFixedFieldIntegers K Ω)]
  [HenselianLocalRing (absoluteInertiaFixedFieldIntegers K Ω)]
  [IsSepClosed (ResidueField (absoluteInertiaFixedFieldIntegers K Ω))]
  (N : NeronModel (absoluteInertiaFixedFieldIntegers K Ω) (absoluteInertiaFixedField K Ω)
    ((AbelianScheme.baseChange (Spec.algebraMap K (absoluteInertiaFixedField K Ω))).obj A))
  (hℓ : IsUnit (ℓ : absoluteInertiaFixedFieldIntegers K Ω))

include hu' hℓ in
/-- Semistability over the strict trait gives square-zero local inertia on the original
rational Tate module. -/
theorem hasSquareZeroMonodromy_of_inertiaFixedField
    (hN : N.HasGeometricSemiabelianReduction) :
    HasSquareZeroMonodromy s (geometricFiberFinite s) A ℓ hu (inertiaGenericPointAction K Ω) := by
  intro σ
  have hσ : inertiaGenericPointAction K Ω σ ∈ (φ).range :=
    inertiaGenericPointAction_range K Ω ▸ ⟨σ, rfl⟩
  obtain ⟨g, hg⟩ := hσ
  have hg' (x : Rational Aₑ (Over.mk t) ℓ) :
      ρ (inertiaGenericPointAction K Ω σ) (q x) = q (ρₑ g x) := by
    rw [← hg]
    exact (rationalBaseChange_monodromy b t (geometricFiberFinite t) (geometricFiberFinite s)
      torsionFiniteEtale A ℓ hu hu' g x).symm
  rw [pow_two]
  exact sub_one_mul_sub_one_eq_zero_of_surjective (q).toLinearMap (q).surjective hg' hg'
    (strictHenselianSemiabelianEchelonTwo W E Aₑ N ℓ hℓ hN Ω t hu' g g)

/-- Under Tate base change, the image of the toric inclusion for the strict trait is the
augmentation for local inertia on the original Tate module. -/
theorem map_range_toricTateInclusion_inertiaFixedField
    {J : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i)) (P : SplitSemiabelianPresentation J) :
    (LinearMap.range (N.toricTateInclusion t ℓ hℓ hu' i hi P)).map (q).toLinearMap =
      LinearAlgebra.actionAugmentationSubmodule ((ρ).comp (inertiaGenericPointAction K Ω)) := by
  rw [strictHenselianToricAugmentation W E Aₑ N Ω t ℓ hℓ hu' J i hi P]
  exact map_inertiaFixedFieldAugmentation K Ω A ℓ hu hu'

/-- For a split presentation of the geometric special identity component, one inertia
operator minus the identity has image equal to the transported toric Tate subspace. -/
theorem exists_inertia_range_eq_toricTate
    (hp : (ringChar 𝓀[K]).Coprime ℓ)
    {J : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i)) (P : SplitSemiabelianPresentation J) :
    ∃ σ : absoluteInertia K Ω,
      LinearMap.range ((ρ (inertiaGenericPointAction K Ω σ)).toLinearMap - 1) =
        (LinearMap.range (N.toricTateInclusion t ℓ hℓ hu' i hi P)).map (q).toLinearMap := by
  have hsq := hasSquareZeroMonodromy_of_inertiaFixedField K Ω A ℓ hu hu' N hℓ
    ⟨J, i, hi, ⟨P⟩⟩
  obtain ⟨σ, hfix⟩ := exists_inertia_fixedVectors_of_hasSquareZeroMonodromy s
    (geometricFiberFinite s) A ℓ hu K Ω hp (inertiaGenericPointAction K Ω)
    (continuous_inertiaGenericPointAction K Ω) hsq
  have hroots (m : ℕ) : ∃ ζ : E, IsPrimitiveRoot ζ (ℓ ^ m) := by
    have hm : IsUnit ((ℓ ^ m : ℕ) : W) := by simpa using hℓ.pow m
    obtain ⟨ζ, hζ⟩ := CommutativeAlgebra.StrictlyHenselianKummerUnits.exists_isPrimitiveRoot
      hm (pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero)
    exact ⟨algebraMap W E ζ, hζ.map_of_injective (IsFractionRing.injective W E)⟩
  obtain ⟨β, hβnd, hβ⟩ := invariantRationalPairing E Aₑ ℓ hroots Ω t hu'
  let β' := LinearMap.BilinForm.congr q β
  have hβ' (τ : absoluteInertia K Ω) (x y : Rational A (Over.mk s) ℓ) :
      β' (ρ (inertiaGenericPointAction K Ω τ) x) (ρ (inertiaGenericPointAction K Ω τ) y) =
        β' x y := by
    obtain ⟨x, rfl⟩ := (q).surjective x
    obtain ⟨y, rfl⟩ := (q).surjective y
    have hτ : inertiaGenericPointAction K Ω τ ∈ (φ).range :=
      inertiaGenericPointAction_range K Ω ▸ ⟨τ, rfl⟩
    obtain ⟨g, hg⟩ := hτ
    have h (z : Rational Aₑ (Over.mk t) ℓ) :
        ρ (inertiaGenericPointAction K Ω τ) (q z) = q (ρₑ g z) := by
      rw [← hg]
      exact (rationalBaseChange_monodromy b t (geometricFiberFinite t) (geometricFiberFinite s)
        torsionFiniteEtale A ℓ hu hu' g z).symm
    rw [h, h]
    simpa only [β', LinearMap.BilinForm.congr_apply, LinearEquiv.symm_apply_apply] using hβ g x y
  obtain ⟨d, hd⟩ := exists_hasRelativeDimension_of_field A
  have hunit : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) := by simpa using hu 1
  obtain ⟨-, hdim, -⟩ := geometricPrimeAdicRank (Spec (.of K)) A d hd ℓ hunit Ω s
  let := hdim
  refine ⟨σ, ?_⟩
  rw [map_range_toricTateInclusion_inertiaFixedField K Ω A ℓ hu hu' N hℓ i hi P]
  exact LinearAlgebra.actionAugmentationRange ℚ_[ℓ] _ _
    ((ρ).comp (inertiaGenericPointAction K Ω)) β' hβ' (hβnd.congr q).2 σ hfix

end StrictTrait

end Langlands.AbelianScheme.Tate.PrimeAdic
