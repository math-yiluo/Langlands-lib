import Langlands.AbelianScheme.Tate.InertiaFixedFieldComponentModel
import Langlands.AbelianScheme.Tate.SemiabelianModelFrobenius

/-! # Arithmetic Frobenius on the absolute inertia invariants -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing ValuativeRel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.LocalGalois Langlands.LocalGalois.SepClosed
open scoped CategoryTheory.MonObj Padic

namespace Langlands.AbelianScheme.NeronBaseChange

open Tate.PrimeAdic
open private absoluteGenericPoint_eq from Langlands.AbelianScheme.Tate.InertiaFixedFieldSpecialization
open GroupScheme.Tate.PrimeAdic (arithmeticFrobeniusTest arithmeticFrobeniusTest_left modelTateAction)

private theorem frobenius_test_square {F D k : Type u} [Field F] [Finite F] [Field D] [Field k]
    [Algebra F k] (f : D →+* D) (hf : ∀ x, f x = x ^ Nat.card F) (e : Spec (.of D) ⟶ Spec (.of k)) :
    Spec.map (CommRingCat.ofHom f) ≫ e = e ≫ (arithmeticFrobeniusTest F k).asHom.left := by
  obtain ⟨ψ, hψ, h⟩ := arithmeticFrobeniusTest_left F k
  obtain ⟨g, rfl⟩ := Spec.map_surjective e
  rw [hψ, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext y
  change f (g.hom y) = g.hom (ψ y)
  rw [hf, h, map_pow]

variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] [IsAlgClosed Ω]

local notation "V" => 𝒪[K]
local notation "E" => absoluteInertiaFixedField K Ω
local notation "W" => absoluteInertiaFixedFieldIntegers K Ω
local notation "F" => ResidueField V
local notation "k" => AlgebraicClosure (ResidueField W)
local notation "s" => Spec.algebraMap E Ω ≫ Spec.algebraMap K E
local notation "Nₑ[" N "]" => NeronModel.inertiaFixedFieldBaseChange K Ω N

private local instance : IsDiscreteValuationRing W := (inertiaFixedFieldStrictTrait K Ω).1
private local instance : IsScalarTower V W E := IsScalarTower.of_algebraMap_eq' rfl

variable {A : AbelianScheme (Spec (.of K))} (ℓ : ℕ) [Fact ℓ.Prime]
  (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of K), ⊤)))
  (hu' : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of (absoluteInertiaFixedField K Ω)), ⊤)))

local notation "ρ" => rationalMonodromyRepresentation s (geometricFiberFinite s)
  torsionFiniteEtale A ℓ hu
local notation "aug" => LinearAlgebra.actionAugmentationSubmodule
  (MonoidHom.comp ρ (inertiaGenericPointAction K Ω))

/-- The strict geometric identity component in generic inertia-invariant coordinates. -/
def inertiaFixedFieldComponentInvariantsEquiv (N : NeronModel V K A) (hℓ : IsUnit (ℓ : W))
    {J : CommGroupScheme (Spec (.of k))} (i : J ⟶ (Nₑ[N]).geometricSpecialFibre)
    (hi : IsRelativeIdentityComponent (Nₑ[N]).geometricSpecialFibre.toGrp (CommGroupScheme.groupHom i)) :
    GroupScheme.Tate.PrimeAdic.Rational J.toGrp (Over.mk (𝟙 _)) ℓ ≃ₗ[ℚ_[ℓ]]
      inertiaFixedFieldInvariantTate K Ω (A := A) ℓ hu :=
  (inertiaFixedFieldComponentTateEquiv K Ω ℓ N i hi).trans
    (inertiaFixedFieldSpecializationEquiv K Ω ℓ hu hu' N hℓ).symm

theorem inertiaFixedFieldComponentInvariantsEquiv_mem_augmentation
    (N : NeronModel V K A) (hℓ : IsUnit (ℓ : W))
    {J : CommGroupScheme (Spec (.of k))} (i : J ⟶ (Nₑ[N]).geometricSpecialFibre)
    (hi : IsRelativeIdentityComponent (Nₑ[N]).geometricSpecialFibre.toGrp (CommGroupScheme.groupHom i))
    (P : SplitSemiabelianPresentation J)
    (x : GroupScheme.Tate.PrimeAdic.Rational J.toGrp (Over.mk (𝟙 _)) ℓ) :
    (inertiaFixedFieldComponentInvariantsEquiv K Ω ℓ hu hu' N hℓ i hi x).val ∈ aug ↔
      x ∈ LinearMap.range (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ P.toricHom) := by
  rw [inertiaFixedFieldSpecializationEquiv_mem_toric K Ω ℓ hu hu' N hℓ i hi P]
  simp only [inertiaFixedFieldComponentInvariantsEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

private theorem specialTest_square (σ : Gal(Ω/K))
    (hσ : ∀ z, (SepClosed.absoluteResidueHom K Ω σ).toRingHom z = z ^ Nat.card F) :
    (inertiaFixedFieldSpecialTestAut K Ω σ).hom.left ≫
      (inertiaFixedFieldGeometricResidueSpecIso K Ω).hom =
    (inertiaFixedFieldGeometricResidueSpecIso K Ω).hom ≫ (arithmeticFrobeniusTest F k).asHom.left :=
  frobenius_test_square («F» := F) (SepClosed.absoluteResidueHom K Ω σ).toRingHom hσ
    (inertiaFixedFieldGeometricResidueSpecIso K Ω).hom

private theorem transport_action {L X Y Z U : Type*} [Field L]
    [AddCommGroup X] [Module L X] [AddCommGroup Y] [Module L Y] [AddCommGroup Z] [Module L Z]
    (e : X ≃ₗ[L] Z) (sp : Y ≃ₗ[L] Z) (v : Y → U) (t : X → X) (r : Z → Z) (g : U → U)
    (hs : ∀ y, ∃ y', v y' = g (v y) ∧ sp y' = r (sp y)) (x : X) (he : e (t x) = r (e x)) :
    v ((e.trans sp.symm) (t x)) = g (v ((e.trans sp.symm) x)) := by
  obtain ⟨y, hy, hy'⟩ := hs (sp.symm (e x))
  have hyx : sp.symm (e (t x)) = y := by
    rw [LinearEquiv.symm_apply_eq, hy', sp.apply_symm_apply, he]
  exact (congrArg v hyx).trans hy

local notation "frob" => CategoryTheory.End.asHom (arithmeticFrobeniusTest F k)

private theorem transport_specialization (N : NeronModel V K A) (hℓ : IsUnit (ℓ : W))
    {J : CommGroupScheme (Spec (.of k))} (i : J ⟶ (Nₑ[N]).geometricSpecialFibre)
    (hi : IsRelativeIdentityComponent (Nₑ[N]).geometricSpecialFibre.toGrp (CommGroupScheme.groupHom i))
    {H : Grp (Over (Spec (.of F)))} (j : J.toGrp ≅ (Over.pullback (Spec.algebraMap F k)).mapGrp.obj H)
    (σ : Gal(Ω/K)) (x : GroupScheme.Tate.PrimeAdic.Rational J.toGrp (Over.mk (𝟙 _)) ℓ)
    (he : inertiaFixedFieldComponentTateEquiv K Ω ℓ N i hi (modelTateAction j ℓ frob x) =
      GroupScheme.Tate.PrimeAdic.rationalPointMap ℓ
        (precompPoints (inertiaFixedFieldSpecialTestAut K Ω σ).hom N.group.toGrp)
        (inertiaFixedFieldComponentTateEquiv K Ω ℓ N i hi x)) :
    (inertiaFixedFieldComponentInvariantsEquiv K Ω ℓ hu hu' N hℓ i hi (modelTateAction j ℓ frob x)).val =
      ρ (fieldPointGaloisActionAt (𝟙 _) (absoluteGenericPoint_eq K Ω) (geometricFiberFinite s) σ)
        (inertiaFixedFieldComponentInvariantsEquiv K Ω ℓ hu hu' N hℓ i hi x).val := by
  exact transport_action (inertiaFixedFieldComponentTateEquiv K Ω ℓ N i hi)
    (inertiaFixedFieldSpecializationEquiv K Ω ℓ hu hu' N hℓ) Subtype.val
    (modelTateAction j ℓ (arithmeticFrobeniusTest F k).asHom)
    (GroupScheme.Tate.PrimeAdic.rationalPointMap ℓ
      (precompPoints (inertiaFixedFieldSpecialTestAut K Ω σ).hom N.group.toGrp))
    (ρ (fieldPointGaloisActionAt (𝟙 _) (absoluteGenericPoint_eq K Ω) (geometricFiberFinite s) σ))
    (inertiaFixedFieldSpecializationEquiv_equivariant K Ω ℓ hu hu' N hℓ σ) x he

omit [IsAlgClosed Ω] in
private theorem model_power {J : CommGroupScheme (Spec (.of k))}
    (P : SplitSemiabelianPresentation J) {H : Grp (Over (Spec (.of F)))}
    (j : J.toGrp ≅ (Over.pullback (Spec.algebraMap F k)).mapGrp.obj H)
    [Smooth H.X.hom] [QuasiCompact H.X.hom] [IsSeparated H.X.hom] : P.HasModelFrobeniusPower j ℓ := by
  have : IsAlgClosure F (ResidueField W) := (inertiaFixedFieldStrictTrait K Ω).2.2.1
  have : Algebra.IsAlgebraic F k := Algebra.IsAlgebraic.trans F (ResidueField W) k
  exact P.hasModelFrobeniusPower j ℓ

local notation "b" => Spec.algebraMap F k
local notation "δ" => geometricSpecialPoint V
local notation "θ" => Iso.hom (inertiaFixedFieldGeometricResidueSpecIso K Ω)

set_option maxHeartbeats 85000 in
private theorem component_action (N : NeronModel V K A) (hℓ : IsUnit (ℓ : W))
    {J : CommGroupScheme (Spec (.of k))} (i : J ⟶ (Nₑ[N]).geometricSpecialFibre)
    (hi : IsRelativeIdentityComponent (Nₑ[N]).geometricSpecialFibre.toGrp (CommGroupScheme.groupHom i))
    {H : Grp (Over (Spec (.of F)))} (j : J.toGrp ≅ (Over.pullback b).mapGrp.obj H)
    (h :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : Over.mk δ ⟶ Over.mk δ) (τ : Over.mk b ⟶ Over.mk b),
      σ.left ≫ θ = θ ≫ τ.left → ∀ x,
      inertiaFixedFieldComponentTateEquiv K Ω ℓ N i hi (modelTateAction j ℓ τ x) =
        GroupScheme.Tate.PrimeAdic.rationalPointMap ℓ (precompPoints σ N.group.toGrp)
          (inertiaFixedFieldComponentTateEquiv K Ω ℓ N i hi x)) :
    ∀ σ : Gal(Ω/K), (∀ z, (SepClosed.absoluteResidueHom K Ω σ).toRingHom z = z ^ Nat.card F) →
      ∀ x, (inertiaFixedFieldComponentInvariantsEquiv K Ω ℓ hu hu' N hℓ i hi
        (modelTateAction j ℓ (arithmeticFrobeniusTest F k).asHom x)).val =
        ρ (fieldPointGaloisActionAt (𝟙 _) (absoluteGenericPoint_eq K Ω) (geometricFiberFinite s) σ)
          (inertiaFixedFieldComponentInvariantsEquiv K Ω ℓ hu hu' N hℓ i hi x).val := by
  intro σ hσ x
  exact transport_specialization K Ω ℓ hu hu' N hℓ i hi j σ x
    (h ℓ (inertiaFixedFieldSpecialTestAut K Ω σ).hom (arithmeticFrobeniusTest F k).asHom
      (specialTest_square K Ω σ hσ) x)

set_option maxHeartbeats 85000 in
/-- A residue field model whose arithmetic action corresponds to every lift of arithmetic
Frobenius on the inertia invariants and admits a common power on the two graded parts. -/
theorem hasInertiaFixedFieldModelFrobenius (N : NeronModel V K A) (hℓ : IsUnit (ℓ : W))
    {J : CommGroupScheme (Spec (.of k))} (i : J ⟶ (Nₑ[N]).geometricSpecialFibre)
    (hi : IsRelativeIdentityComponent (Nₑ[N]).geometricSpecialFibre.toGrp (CommGroupScheme.groupHom i))
    (P : SplitSemiabelianPresentation J) :
  ∃ (H : Grp (Over (Spec (.of F)))) (j : J.toGrp ≅ (Over.pullback (Spec.algebraMap F k)).mapGrp.obj H),
    P.HasModelFrobeniusPower j ℓ ∧
    ∀ σ : Gal(Ω/K), (∀ z, (SepClosed.absoluteResidueHom K Ω σ).toRingHom z = z ^ Nat.card F) →
      ∀ x, (inertiaFixedFieldComponentInvariantsEquiv K Ω ℓ hu hu' N hℓ i hi
        (modelTateAction j ℓ (arithmeticFrobeniusTest F k).asHom x)).val =
        ρ (fieldPointGaloisActionAt (𝟙 _) (absoluteGenericPoint_eq K Ω) (geometricFiberFinite s) σ)
          (inertiaFixedFieldComponentInvariantsEquiv K Ω ℓ hu hu' N hℓ i hi x).val := by
  obtain ⟨H, j, hs, hq, ht, h⟩ := hasInertiaFixedFieldComponentModel K Ω N i hi
  exact ⟨H, j, model_power K Ω ℓ P j, component_action K Ω ℓ hu hu' N hℓ i hi j h⟩

end Langlands.AbelianScheme.NeronBaseChange
