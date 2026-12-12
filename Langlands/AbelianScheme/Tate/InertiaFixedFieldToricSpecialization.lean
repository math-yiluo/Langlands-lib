import Langlands.AbelianScheme.Tate.InertiaFixedFieldSpecialization

/-! # Toric specialization of the absolute inertia augmentation -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing ValuativeRel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.LocalGalois Langlands.LocalGalois.SepClosed
open scoped CategoryTheory.MonObj Padic TensorProduct

namespace Langlands.AbelianScheme.NeronBaseChange

open Tate.PrimeAdic
open GroupScheme.Tate.PrimeAdic (rationalPointMap rationalPointMap_comp rationalPointMap_injective)

variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] [IsAlgClosed Ω]

local notation "V" => 𝒪[K]
local notation "E" => absoluteInertiaFixedField K Ω
local notation "W" => absoluteInertiaFixedFieldIntegers K Ω
local notation "β" => Spec.algebraMap V W
local notation "b" => Spec.algebraMap K E
local notation "t" => Spec.algebraMap E Ω
local notation "s" => t ≫ b
local notation "δ" => geometricSpecialPoint V
private local instance : IsDiscreteValuationRing W := (inertiaFixedFieldStrictTrait K Ω).1
private local instance : HenselianLocalRing W := (inertiaFixedFieldStrictTrait K Ω).2.1
private local instance : IsSepClosed (ResidueField W) := by
  let : IsAlgClosed (ResidueField W) := (inertiaFixedFieldStrictTrait K Ω).2.2.1.isAlgClosed
  infer_instance
private local instance : IsScalarTower V W E := IsScalarTower.of_algebraMap_eq' rfl

variable {A : AbelianScheme (Spec (.of K))} (ℓ : ℕ) [Fact ℓ.Prime]
  (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of K), ⊤)))
  (hu' : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of (absoluteInertiaFixedField K Ω)), ⊤)))

local notation "Nₑ[" N "]" => NeronModel.inertiaFixedFieldBaseChange K Ω N
local notation "q" => Tate.PrimeAdic.rationalBaseChange b A (Over.mk t) ℓ
local notation "eᵢ[" N "]" => inertiaFixedFieldIntegralPointsEquiv K Ω N
local notation "eₛ[" N "]" => inertiaFixedFieldSpecialPointsEquiv K Ω N

open private restrictionOfPoints_compare bijective_rationalPointMap_of_equiv
  from Langlands.AbelianScheme.Tate.InertiaFixedFieldSpecialization

/-- Read the Tate module of the strict geometric special fibre at the geometric special
point of the original trait. -/
def inertiaFixedFieldSpecialTateEquiv (N : NeronModel V K A) :
    GroupScheme.Tate.PrimeAdic.Rational (Nₑ[N]).geometricSpecialFibre.toGrp (Over.mk (𝟙 _)) ℓ ≃ₗ[ℚ_[ℓ]]
      GroupScheme.Tate.PrimeAdic.Rational N.group.toGrp (Over.mk δ) ℓ :=
  LinearEquiv.ofBijective _ (bijective_rationalPointMap_of_equiv ℓ (eₛ[N]))

local notation "sp[" N "," h "]" => inertiaFixedFieldSpecializationEquiv K Ω ℓ hu hu' N h
local notation "c[" N "]" => inertiaFixedFieldSpecialTateEquiv K Ω ℓ N

private theorem fixedTateEquiv_symm_val
    {R L F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsSepClosed (ResidueField R)]
    [Field L] [Algebra R L] [IsFractionRing R L]
    {B : AbelianScheme (Spec (.of L))} (M : NeronModel R L B)
    [Field F] [IsAlgClosed F] (a : Spec (.of F) ⟶ Spec (.of L))
    (h : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤)))
    (w : GroupScheme.Tate.PrimeAdic.Rational M.group.toGrp (Over.mk (𝟙 _)) ℓ) :
    ((M.fixedTateEquiv a ℓ h).symm w).val = rationalPointMap ℓ (M.geometricPointsHom a) w :=
  rfl

omit [IsAlgClosed Ω] in
private theorem specialTateEquiv_apply (N : NeronModel V K A)
    (y : GroupScheme.Tate.PrimeAdic.Rational (Nₑ[N]).geometricSpecialFibre.toGrp (Over.mk (𝟙 _)) ℓ) :
    (c[N]) y = rationalPointMap ℓ (eₛ[N]).toMonoidHom y := rfl

/-- Inverse specialization through the strict model agrees with inverse specialization
on absolute inertia invariants followed by inclusion into the full generic module. -/
theorem inertiaFixedFieldSpecializationEquiv_symm_compare (N : NeronModel V K A)
    (hℓ : IsUnit (ℓ : W))
    (y : GroupScheme.Tate.PrimeAdic.Rational (Nₑ[N]).geometricSpecialFibre.toGrp (Over.mk (𝟙 _)) ℓ) :
    ((sp[N,hℓ]).symm ((c[N]) y)).val =
      q (((Nₑ[N]).fixedTateEquiv t ℓ hu').symm (((Nₑ[N]).specialTateEquiv ℓ hℓ).symm y)).val := by
  obtain ⟨w, rfl⟩ := ((Nₑ[N]).specialTateEquiv ℓ hℓ).surjective y
  have he : (sp[N,hℓ]).symm ((c[N]) ((Nₑ[N]).specialTateEquiv ℓ hℓ w)) =
      (inertiaFixedFieldIntegralTateEquiv K Ω ℓ hu hu' N).symm
        (rationalPointMap ℓ (eᵢ[N]).toMonoidHom w) := by
    rw [LinearEquiv.symm_apply_eq, specialTateEquiv_apply]
    exact (inertiaFixedFieldSpecializationEquiv_on_restriction K Ω ℓ hu hu' N hℓ w).symm
  rw [he, LinearEquiv.symm_apply_apply, inertiaFixedFieldIntegralTateEquiv_symm_val,
    fixedTateEquiv_symm_val]
  exact LinearMap.congr_fun (restrictionOfPoints_compare K Ω ℓ N) w

/-- Read the strict special identity component at the geometric point of the original model. -/
def inertiaFixedFieldComponentTateEquiv (N : NeronModel V K A)
    {J : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ (Nₑ[N]).geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent (Nₑ[N]).geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i)) :
    GroupScheme.Tate.PrimeAdic.Rational J.toGrp (Over.mk (𝟙 _)) ℓ ≃ₗ[ℚ_[ℓ]]
      GroupScheme.Tate.PrimeAdic.Rational N.group.toGrp (Over.mk δ) ℓ :=
  ((Nₑ[N]).identityComponentTateEquiv ℓ i hi).trans (c[N])

local notation "ρ" => rationalMonodromyRepresentation s (geometricFiberFinite s)
  torsionFiniteEtale A ℓ hu
local notation "aug" => LinearAlgebra.actionAugmentationSubmodule
  (MonoidHom.comp ρ (inertiaGenericPointAction K Ω))

/-- In specialization coordinates on the strict identity component, the absolute inertia
augmentation is precisely the image of the torus. -/
theorem inertiaFixedFieldSpecializationEquiv_mem_toric (N : NeronModel V K A)
    (hℓ : IsUnit (ℓ : W))
    {J : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ (Nₑ[N]).geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent (Nₑ[N]).geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i)) (P : SplitSemiabelianPresentation J)
    (x : inertiaFixedFieldInvariantTate K Ω (A := A) ℓ hu) :
    x.val ∈ aug ↔ (inertiaFixedFieldComponentTateEquiv K Ω ℓ N i hi).symm ((sp[N,hℓ]) x) ∈
      LinearMap.range (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
        (CommGroupScheme.groupHom (P.torusIso.hom ≫ CommGroupScheme.kernelι P.quotientMap))) := by
  let e := inertiaFixedFieldComponentTateEquiv K Ω ℓ N i hi
  let f := GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
    (CommGroupScheme.groupHom (P.torusIso.hom ≫ CommGroupScheme.kernelι P.quotientMap))
  let g := (Nₑ[N]).toricTateInclusion t ℓ hℓ hu' i hi P
  have hg (z) : ((sp[N,hℓ]).symm (e (f z))).val = q (g z) :=
    inertiaFixedFieldSpecializationEquiv_symm_compare K Ω ℓ hu hu' N hℓ
      ((Nₑ[N]).identityComponentTateEquiv ℓ i hi (f z))
  rw [← map_range_toricTateInclusion_inertiaFixedField K Ω A ℓ hu hu' (Nₑ[N]) hℓ i hi P]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, hz⟩
    refine ⟨z, ?_⟩
    apply (LinearEquiv.eq_symm_apply e).2
    apply (LinearEquiv.symm_apply_eq (sp[N,hℓ])).1
    exact Subtype.ext ((hg z).trans hz)
  · rintro ⟨z, hz⟩
    refine ⟨g z, ⟨z, rfl⟩, (hg z).symm.trans ?_⟩
    change f z = e.symm ((sp[N,hℓ]) x) at hz
    rw [hz, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

end Langlands.AbelianScheme.NeronBaseChange
