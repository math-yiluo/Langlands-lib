import Langlands.AbelianScheme.Tate.InertiaFixedFieldModelFrobenius
import Langlands.AbelianScheme.Tate.SemiabelianModelWeights
import Langlands.LinearAlgebra.SquareZeroMonodromyFiltration

/-! # The square-zero filtration on the generic Tate module -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing ValuativeRel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.LocalGalois Langlands.LocalGalois.SepClosed
open Langlands.LinearAlgebra
open scoped CategoryTheory.MonObj Padic TensorProduct

namespace Langlands.AbelianScheme.NeronBaseChange

open Tate.PrimeAdic
open GroupScheme.Tate.PrimeAdic (arithmeticFrobeniusTest modelTateAction)
open private absoluteGenericPoint_eq from Langlands.AbelianScheme.Tate.InertiaFixedFieldSpecialization

private theorem range_eq_of_ker_le {L X : Type*} [Field L] [AddCommGroup X] [Module L X]
    [FiniteDimensional L X] {f g : Module.End L X} (hk : LinearMap.ker f ≤ LinearMap.ker g)
    (hr : LinearMap.range f ≤ LinearMap.range g) : LinearMap.range f = LinearMap.range g := by
  apply Submodule.eq_of_le_of_finrank_le hr
  have := Submodule.finrank_mono hk
  have hf := f.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  omega

private theorem filtration_of_equiv {L X Y D : Type*} [Field L] [AddCommGroup X] [Module L X]
    [AddCommGroup Y] [Module L Y] [AddCommGroup D] [Module L D]
    {T R : Module.End L X} {U : Module.End L Y} {S : Submodule L X}
    (e : Y ≃ₗ[L] S) (i : D →ₗ[L] Y) (hk : LinearMap.ker R = S) (hs : R ^ 2 = 0)
    (hr : ∀ y, (e y).val ∈ LinearMap.range R ↔ y ∈ LinearMap.range i)
    (ht : ∀ y, (e (U y)).val = T (e y).val) :
    HasSquareZeroFiltration T R U (S.subtype.comp e.toLinearMap) i := by
  refine ⟨S.subtype_injective.comp e.injective, ?_, ?_, LinearMap.ext fun y => (ht y).symm⟩
  · rw [LinearMap.exact_iff, hk, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      Submodule.range_subtype]
  · apply le_antisymm
    · rintro x ⟨z, rfl⟩
      have hz : R z ∈ S := hk ▸ LinearMap.mem_ker.mpr (show (R * R) z = 0 by rw [← sq, hs]; rfl)
      obtain ⟨y, hy⟩ := e.surjective ⟨_, hz⟩
      have hy' : (e y).val = R z := congrArg Subtype.val hy
      obtain ⟨d, hd⟩ := (hr y).mp (by rw [hy']; exact LinearMap.mem_range_self _ _)
      exact ⟨d, (congrArg (fun w => (e w).val) hd).trans hy'⟩
    · rintro x ⟨d, rfl⟩
      exact (hr _).mpr (LinearMap.mem_range_self i d)

variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] [IsAlgClosed Ω]

local notation "V" => 𝒪[K]
local notation "E" => absoluteInertiaFixedField K Ω
local notation "W" => absoluteInertiaFixedFieldIntegers K Ω
local notation "b" => Spec.algebraMap K E
local notation "t" => Spec.algebraMap E Ω
local notation "s" => t ≫ b
private local instance : IsDiscreteValuationRing W := (inertiaFixedFieldStrictTrait K Ω).1
private local instance : HenselianLocalRing W := (inertiaFixedFieldStrictTrait K Ω).2.1
private local instance : IsSepClosed (ResidueField W) := by
  let : IsAlgClosed (ResidueField W) := (inertiaFixedFieldStrictTrait K Ω).2.2.1.isAlgClosed
  infer_instance
private local instance : IsScalarTower V W E := IsScalarTower.of_algebraMap_eq' rfl

variable {A : AbelianScheme (Spec (.of K))} (ℓ : ℕ) [Fact ℓ.Prime]
  (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of K), ⊤)))
  (hu' : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of (absoluteInertiaFixedField K Ω)), ⊤)))

local notation "F" => ResidueField V
local notation "k" => AlgebraicClosure (ResidueField W)
local notation "Nₑ[" N "]" => NeronModel.inertiaFixedFieldBaseChange K Ω N
local notation "ρ" => rationalMonodromyRepresentation s (geometricFiberFinite s)
  torsionFiniteEtale A ℓ hu
local notation "R[" τ "]" => (LinearEquiv.toLinearMap (ρ (inertiaGenericPointAction K Ω τ)) - 1)
local notation "G[" σ "]" => LinearEquiv.toLinearMap (ρ (fieldPointGaloisActionAt (𝟙 _)
  (absoluteGenericPoint_eq K Ω) (geometricFiberFinite s) σ))
local notation "S" => inertiaFixedFieldInvariantTate K Ω (A := A) ℓ hu
local notation "aug" => actionAugmentationSubmodule (MonoidHom.comp ρ (inertiaGenericPointAction K Ω))
local notation "ι[" P "]" => GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
  (SplitSemiabelianPresentation.toricHom P)

include hu' in
private theorem exists_simultaneous_inertia (N : NeronModel V K A) (hℓ : IsUnit (ℓ : W))
    (hp : (ringChar F).Coprime ℓ)
    {J : CommGroupScheme (Spec (.of k))} (i : J ⟶ (Nₑ[N]).geometricSpecialFibre)
    (hi : IsRelativeIdentityComponent (Nₑ[N]).geometricSpecialFibre.toGrp (CommGroupScheme.groupHom i))
    (P : SplitSemiabelianPresentation J) :
    ∃ τ : absoluteInertia K Ω, LinearMap.ker (R[τ]) = S ∧ LinearMap.range (R[τ]) = aug ∧
      (R[τ]) ^ 2 = 0 := by
  have hsq := hasSquareZeroMonodromy_of_inertiaFixedField K Ω A ℓ hu hu' (Nₑ[N]) hℓ
    ⟨J, i, hi, ⟨P⟩⟩
  obtain ⟨τ, hτ⟩ := exists_inertia_fixedVectors_of_hasSquareZeroMonodromy s
    (geometricFiberFinite s) A ℓ hu K Ω hp (inertiaGenericPointAction K Ω)
    (continuous_inertiaGenericPointAction K Ω) hsq
  obtain ⟨τ₀, hτ₀⟩ := exists_inertia_range_eq_toricTate K Ω A ℓ hu hu' (Nₑ[N]) hℓ hp i hi P
  rw [map_range_toricTateInclusion_inertiaFixedField K Ω A ℓ hu hu' (Nₑ[N]) hℓ i hi P] at hτ₀
  have hk : LinearMap.ker (R[τ]) = S := by
    ext x
    rw [mem_inertiaFixedFieldInvariantTate, LinearMap.mem_ker, LinearMap.sub_apply,
      Module.End.one_apply, sub_eq_zero]
    exact hτ x
  obtain ⟨d, hd⟩ := exists_hasRelativeDimension_of_field A
  have hunit : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) := by simpa using hu 1
  obtain ⟨-, hdim, -⟩ := geometricPrimeAdicRank (Spec (.of K)) A d hd ℓ hunit Ω s
  refine ⟨τ, hk, Eq.trans (range_eq_of_ker_le ?_ ?_) hτ₀, hsq τ⟩
  · rw [hk]
    exact iInf_le (fun z : absoluteInertia K Ω => LinearMap.ker (R[z])) τ₀
  · rw [hτ₀]
    exact le_iSup (fun z : absoluteInertia K Ω => LinearMap.range (R[z])) τ

/-- The special identity component embedded by inverse specialization. -/
def strictComponentTateEmbedding (N : NeronModel V K A) (hℓ : IsUnit (ℓ : W))
    {J : CommGroupScheme (Spec (.of k))} (i : J ⟶ (Nₑ[N]).geometricSpecialFibre)
    (hi : IsRelativeIdentityComponent (Nₑ[N]).geometricSpecialFibre.toGrp (CommGroupScheme.groupHom i)) :
    GroupScheme.Tate.PrimeAdic.Rational J.toGrp (Over.mk (𝟙 _)) ℓ →ₗ[ℚ_[ℓ]] Rational A (Over.mk s) ℓ :=
  (S).subtype.comp (inertiaFixedFieldComponentInvariantsEquiv K Ω ℓ hu hu' N hℓ i hi).toLinearMap

/-- One inertia difference gives the filtration with the stated weights on its kernel
for a common positive arithmetic Frobenius power. -/
theorem exists_inertiaFixedFieldFiltration [Algebra ℚ_[ℓ] ℂ]
    (N : NeronModel V K A) (hℓ : IsUnit (ℓ : W)) (hp : (ringChar F).Coprime ℓ)
    {J : CommGroupScheme (Spec (.of k))} (i : J ⟶ (Nₑ[N]).geometricSpecialFibre)
    (hi : IsRelativeIdentityComponent (Nₑ[N]).geometricSpecialFibre.toGrp (CommGroupScheme.groupHom i))
    (P : SplitSemiabelianPresentation J) :
    ∃ (τ : absoluteInertia K Ω) (n : ℕ)
      (U : Module.End ℚ_[ℓ] (GroupScheme.Tate.PrimeAdic.Rational J.toGrp (Over.mk (𝟙 _)) ℓ)),
      0 < n ∧ HasSemiabelianWeights (Nat.card F ^ n) (U.baseChange ℂ) ((ι[P]).baseChange ℂ) ∧
      ∀ σ : Gal(Ω/K), (∀ z, (SepClosed.absoluteResidueHom K Ω σ).toRingHom z = z ^ Nat.card F) →
        HasSquareZeroFiltration ((G[σ]) ^ n) (R[τ]) U
          (strictComponentTateEmbedding K Ω ℓ hu hu' N hℓ i hi) (ι[P]) := by
  obtain ⟨τ, hk, hr, hs⟩ := exists_simultaneous_inertia K Ω ℓ hu hu' N hℓ hp i hi P
  obtain ⟨H, j, hj, hj'⟩ := hasInertiaFixedFieldModelFrobenius K Ω ℓ hu hu' N hℓ i hi P
  have hkℓ : (ℓ : k) ≠ 0 := by
    simpa using (hℓ.map ((algebraMap (ResidueField W) k).comp (residue W))).ne_zero
  obtain ⟨n, hn, hw⟩ := P.exists_hasSemiabelianWeights j ℓ hkℓ hj
  let T := modelTateAction j ℓ (arithmeticFrobeniusTest F k).asHom
  refine ⟨τ, n, T ^ n, hn, hw, ?_⟩
  intro σ hσ
  have hf : HasSquareZeroFiltration (G[σ]) (R[τ]) T
      (strictComponentTateEmbedding K Ω ℓ hu hu' N hℓ i hi) (ι[P]) :=
    filtration_of_equiv (inertiaFixedFieldComponentInvariantsEquiv K Ω ℓ hu hu' N hℓ i hi)
      (ι[P]) hk hs (fun y => by
        rw [hr]
        exact inertiaFixedFieldComponentInvariantsEquiv_mem_augmentation K Ω ℓ hu hu' N hℓ i hi P y)
      (hj' σ hσ)
  exact hf.pow n

end Langlands.AbelianScheme.NeronBaseChange
