import Langlands.GroupTheory.CocycleSplittingCoordinates
import Mathlib.Algebra.Category.Grp.Injective

/-! # Restriction of forms on invariant splitting tensors -/

noncomputable section

universe u

open CategoryTheory
open scoped MonoidalCategory TensorProduct

namespace Langlands.NormalizedTwoCocycle.SplittingModule

open Tate

set_option backward.isDefEq.respectTransparency false
attribute [-instance] ULift.module ULift.smulLeft ULift.distribSMul ULift.distribMulAction
    ULift.smulZeroClass ULift.mulAction ULift.smulWithZero ULift.mulActionWithZero

variable {B : Type u} [AddCommGroup B] [Module Scalars.{u} B]

/-- An additive map between modules over lifted integers is automatically linear. -/
def linearOfAdd {M : Type u} [AddCommGroup M] [Module Scalars.{u} M] (f : M →+ B) :
    M →ₗ[Scalars.{u}] B where
  toFun := f
  map_add' := f.map_add
  map_smul' := fun r v => map_intCast_smul f Scalars.{u} Scalars.{u} r.down v

lemma extendLinear [DivisibleBy B ℤ] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module Scalars.{u} M] [Module Scalars.{u} N]
    (i : M →ₗ[Scalars.{u}] N) (f : M →ₗ[Scalars.{u}] B) (h : ∀ x, i x = 0 → f x = 0) :
    ∃ l : N →ₗ[Scalars.{u}] B, ∀ x, l (i x) = f x := by
  let j := i.toAddMonoidHom
  have hk : j.ker ≤ f.toAddMonoidHom.ker := fun x => h x
  obtain ⟨l, hl⟩ := (Module.Baer.of_divisible B).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift j) (QuotientAddGroup.kerLift_injective j)
    (QuotientAddGroup.lift j.ker f.toAddMonoidHom hk)
  exact ⟨linearOfAdd l, fun x => DFunLike.congr_fun hl (QuotientAddGroup.mk' j.ker x)⟩

variable {G A : Type u} [Group G] [Fintype G] [CommGroup A] [MulDistribMulAction G A]
    (c : NormalizedTwoCocycle G A) (D : Rep.{u} Scalars.{u} G)

local notation "V" => (splitting c ⊗ D : Rep _ G)
local notation "U" => (coefficientRepresentation G A ⊗ D : Rep _ G)

/-- Restrict a linear form to the invariant coefficient tensors. -/
def restrictForm (f : (V).ρ.invariants →ₗ[Scalars.{u}] B) :
    (U).ρ.invariants →ₗ[Scalars.{u}] B := f.comp (includeFixed c D)

/-- A form on all coefficient tensors gives a form on the splitting invariants
by projecting before evaluating. -/
def formOfTensor (φ : U →ₗ[Scalars.{u}] B) : (V).ρ.invariants →ₗ[Scalars.{u}] B :=
  φ.comp ((firstTensor c D).comp (V).ρ.invariants.subtype)

lemma restrictForm_formOfTensor (φ : U →ₗ[Scalars.{u}] B) (x : (U).ρ.invariants) :
    restrictForm c D (formOfTensor c D φ) x = φ x.val :=
  congrArg φ (first_include c D x.val)

lemma exists_restrictForm [DivisibleBy B ℤ] (χ : (U).ρ.invariants →ₗ[Scalars.{u}] B) :
    ∃ φ : U →ₗ[Scalars.{u}] B, restrictForm c D (formOfTensor c D φ) = χ := by
  obtain ⟨φ, hφ⟩ := extendLinear (U).ρ.invariants.subtype χ (by
    intro x hx
    rw [show x = 0 from Subtype.ext hx, map_zero])
  exact ⟨φ, LinearMap.ext fun x => (restrictForm_formOfTensor c D φ x).trans (hφ x)⟩

/-- Two forms restrict equally precisely when their two cocycles differ by a
coboundary. The sign here evaluates that coboundary as `g • b - b`. -/
theorem restrictForm_eq_iff [DivisibleBy B ℤ] [Module.Free Scalars.{u} D]
    (hc : IsTateClass (coefficientRepresentation G A) (cohomologyClass c))
    (f h : (V).ρ.invariants →ₗ[Scalars.{u}] B) :
    restrictForm c D f = restrictForm c D h ↔
      ∃ b : D →ₗ[Scalars.{u}] B, ∀ x d,
        f (normSymbol c D x d) - h (normSymbol c D x d) = b (D.ρ x.right⁻¹ d) - b d := by
  constructor
  · intro he
    obtain ⟨b, hb⟩ := extendLinear (boundary c D) (f - h) (by
      intro x hx
      obtain ⟨y, rfl⟩ := exists_includeFixed c D x hx
      exact sub_eq_zero.mpr (LinearMap.congr_fun he y))
    refine ⟨b, fun x d => ?_⟩
    have hh := hb (normSymbol c D x d)
    rw [boundary_normSymbol, map_sub] at hh
    exact hh.symm
  · rintro ⟨b, hb⟩
    have he : f - h = b.comp (boundary c D) := by
      apply normSymbol_ext c D hc
      intro x d
      rw [LinearMap.sub_apply, LinearMap.comp_apply, boundary_normSymbol, map_sub, hb]
    apply LinearMap.ext
    intro y
    apply sub_eq_zero.mp
    change (f - h) (includeFixed c D y) = 0
    rw [he, LinearMap.comp_apply, boundary_includeFixed, map_zero]

attribute [local instance] abelianizationCoefficientModule

lemma normSymbol_inl (a : A) (d : D) :
    normSymbol c D (Extension.inl c a) d =
      includeFixed c D (normToInvariants U (Additive.ofMul a ⊗ₜ[Scalars.{u}] d)) := by
  have hs : symbol c (Extension.inl c a) =
      ((Additive.ofMul a, 0) : Carrier (G := G) (A := A)) := by
    apply Prod.ext
    · rfl
    · exact augmentationCocycle_one
  apply Subtype.ext
  change (V).ρ.norm (symbol c (Extension.inl c a) ⊗ₜ[Scalars.{u}] d) =
    includeTensor c D ((U).ρ.norm (Additive.ofMul a ⊗ₜ[Scalars.{u}] d))
  rw [hs, Representation.norm, Representation.norm, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum]
  exact Finset.sum_congr rfl fun g _ => includeTensor_action c D g
    (Additive.ofMul a ⊗ₜ[Scalars.{u}] d)

lemma formOfTensor_normSymbol (φ : U →ₗ[Scalars.{u}] B) (x : c.Extension) (d : D) :
    formOfTensor c D φ (normSymbol c D x d) =
      ∑ g : G, φ (Additive.ofMul ((g • x.left) * c (g, x.right)) ⊗ₜ[Scalars.{u}] D.ρ g d) := by
  change φ (firstTensor c D ((V).ρ.norm (symbol c x ⊗ₜ[Scalars.{u}] d))) = _
  rw [Representation.norm, LinearMap.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  change φ ((coefficientAction g (Additive.ofMul x.left) +
    twist c g (augmentationCocycle x.right).val) ⊗ₜ[Scalars.{u}] D.ρ g d) = _
  rw [twist_augmentationCocycle]
  rfl

end Langlands.NormalizedTwoCocycle.SplittingModule
