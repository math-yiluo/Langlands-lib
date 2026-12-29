import Langlands.GroupTheory.CocycleSplittingPairing

/-! # The coefficient subgroup of invariant splitting tensors -/

noncomputable section

universe u

open CategoryTheory
open scoped MonoidalCategory TensorProduct

namespace Langlands.NormalizedTwoCocycle.SplittingModule

set_option backward.isDefEq.respectTransparency false
attribute [-instance] ULift.module ULift.smulLeft ULift.distribSMul ULift.distribMulAction
    ULift.smulZeroClass ULift.mulAction ULift.smulWithZero ULift.mulActionWithZero

variable {G A : Type u} [Group G] [Fintype G] [CommGroup A] [MulDistribMulAction G A]
    (c : NormalizedTwoCocycle G A) (D : Rep.{u} Scalars.{u} G)

attribute [local instance] abelianizationCoefficientModule

local notation "V" => (splitting c ⊗ D : Rep _ G)
local notation "U" => (coefficientRepresentation G A ⊗ D : Rep _ G)

/-- Inclusion from tensors with coefficient group into splitting tensors. -/
def includeTensor : U →ₗ[Scalars.{u}] V :=
  TensorProduct.map (LinearMap.inl Scalars.{u} (Additive A) (Ideal G)) (LinearMap.id (M := D))

/-- Projection to the coefficient tensor, forgetting the group action. -/
def firstTensor : V →ₗ[Scalars.{u}] U :=
  TensorProduct.map (LinearMap.fst Scalars.{u} (Additive A) (Ideal G)) (LinearMap.id (M := D))

lemma first_include (x : U) : firstTensor c D (includeTensor c D x) = x := by
  have h : (firstTensor c D).comp (includeTensor c D) = LinearMap.id := by
    apply TensorProduct.ext'
    intro a d
    rfl
  exact LinearMap.congr_fun h x

lemma includeTensor_action (g : G) (x : U) :
    (V).ρ g (includeTensor c D x) = includeTensor c D ((U).ρ g x) := by
  have h : ((V).ρ g).comp (includeTensor c D) = (includeTensor c D).comp ((U).ρ g) := by
    apply TensorProduct.ext'
    intro a d
    change Additive A at a
    change ((coefficientAction g a + twist c g 0, (ideal G).ρ g 0) : Carrier (G := G) (A := A))
      ⊗ₜ[Scalars.{u}] D.ρ g d = ((coefficientAction g a, 0) : Carrier (G := G) (A := A))
      ⊗ₜ[Scalars.{u}] D.ρ g d
    rw [map_zero, add_zero, map_zero]
  exact LinearMap.congr_fun h x

/-- The coefficient tensors included into the invariant splitting tensors. -/
def includeFixed : (U).ρ.invariants →ₗ[Scalars.{u}] (V).ρ.invariants :=
  ((includeTensor c D).comp (U).ρ.invariants.subtype).codRestrict _ (by
    intro x g
    exact (includeTensor_action c D g x.val).trans (congrArg _ (x.property g)))

lemma includeFixed_val (x : (U).ρ.invariants) :
    (includeFixed c D x).val = includeTensor c D x.val := rfl

/-- Evaluation at a regular coordinate after projecting to the augmentation ideal. -/
def coordinateTensor (g : G) : V →ₗ[Scalars.{u}] D :=
  TensorProduct.lift ((LinearMap.lsmul Scalars.{u} D).comp
    ((LinearMap.proj g).comp ((coordinateSum G).ker.subtype.comp
      (LinearMap.snd Scalars.{u} (Additive A) (Ideal G)))))

lemma coordinateTensor_tmul (g : G) (s : splitting c) (d : D) :
    coordinateTensor c D g (s ⊗ₜ[Scalars.{u}] d) = s.2.val g • d := rfl

lemma coordinateTensor_action (g : G) (x : V) :
    coordinateTensor c D 1 ((V).ρ g x) = D.ρ g (coordinateTensor c D g x) := by
  have h : (coordinateTensor c D 1).comp ((V).ρ g) =
      (D.ρ g).comp (coordinateTensor c D g) := by
    apply TensorProduct.ext'
    intro s d
    change s.2.val (1 * g) • D.ρ g d = D.ρ g (s.2.val g • d)
    rw [one_mul, map_smul]
  exact LinearMap.congr_fun h x

lemma coordinateTensor_include (g : G) (x : U) :
    coordinateTensor c D g (includeTensor c D x) = 0 := by
  have h : (coordinateTensor c D g).comp (includeTensor c D) = 0 := by
    apply TensorProduct.ext'
    intro a d
    exact zero_smul Scalars.{u} d
  exact LinearMap.congr_fun h x

lemma tensor_expansion (x : V) : x = includeTensor c D (firstTensor c D x) +
    ∑ g : G, symbol c (Extension.sectionMap c g⁻¹) ⊗ₜ[Scalars.{u}] coordinateTensor c D g x := by
  let l (g : G) : V →ₗ[Scalars.{u}] V :=
    (TensorProduct.mk Scalars.{u} (splitting c) D (symbol c (Extension.sectionMap c g⁻¹))).comp
      (coordinateTensor c D g)
  have h : LinearMap.id = (includeTensor c D).comp (firstTensor c D) + ∑ g, l g := by
    apply TensorProduct.ext'
    intro s d
    erw [LinearMap.id_apply, LinearMap.add_apply, LinearMap.sum_apply]
    have h₀ : (includeTensor c D).comp (firstTensor c D) (s ⊗ₜ[Scalars.{u}] d) =
        symbol c (Extension.inl c s.1.toMul) ⊗ₜ[Scalars.{u}] d := by
      have hs : symbol c (Extension.inl c s.1.toMul) =
          ((s.1, 0) : Carrier (G := G) (A := A)) := by
        apply Prod.ext
        · rfl
        · exact augmentationCocycle_one
      rw [hs]
      rfl
    erw [h₀]
    change s ⊗ₜ[Scalars.{u}] d = symbol c (Extension.inl c s.1.toMul) ⊗ₜ[Scalars.{u}] d +
      ∑ g : G, symbol c (Extension.sectionMap c g⁻¹) ⊗ₜ[Scalars.{u}] (s.2.val g • d)
    conv => lhs; rw [symbol_expansion c s, TensorProduct.add_tmul, TensorProduct.sum_tmul]
    simp only [TensorProduct.smul_tmul]
  have hx := LinearMap.congr_fun h x
  rw [LinearMap.add_apply, LinearMap.sum_apply] at hx
  exact hx

/-- The identity coordinate of an invariant tensor detects its augmentation part. -/
def boundary : (V).ρ.invariants →ₗ[Scalars.{u}] D :=
  (coordinateTensor c D 1).comp (V).ρ.invariants.subtype

lemma boundary_includeFixed (x : (U).ρ.invariants) : boundary c D (includeFixed c D x) = 0 :=
  coordinateTensor_include c D 1 x.val

lemma exists_includeFixed (x : (V).ρ.invariants) (hx : boundary c D x = 0) :
    ∃ y : (U).ρ.invariants, includeFixed c D y = x := by
  have hz (g : G) : coordinateTensor c D g x.val = 0 := by
    have he := coordinateTensor_action c D g x.val
    rw [x.property g, show coordinateTensor c D 1 x.val = 0 from hx] at he
    have hz := congrArg (D.ρ g⁻¹) he
    rw [map_zero, ← LinearMap.comp_apply, ← Rep.ρ_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] at hz
    exact hz.symm
  have he : includeTensor c D (firstTensor c D x.val) = x.val := by
    simpa only [hz, TensorProduct.tmul_zero, Finset.sum_const_zero, add_zero] using
      (tensor_expansion c D x.val).symm
  refine ⟨⟨firstTensor c D x.val, ?_⟩, Subtype.ext he⟩
  intro g
  apply (show Function.LeftInverse (firstTensor c D) (includeTensor c D) from
    first_include c D).injective
  rw [← includeTensor_action, he, x.property g]

lemma boundary_normSymbol (x : c.Extension) (d : D) :
    boundary c D (normSymbol c D x d) = D.ρ x.right⁻¹ d - d := by
  classical
  change coordinateTensor c D 1 ((V).ρ.norm (symbol c x ⊗ₜ[Scalars.{u}] d)) = _
  rw [Representation.norm, LinearMap.sum_apply, map_sum]
  simp only [coordinateTensor_action, coordinateTensor_tmul]
  change ∑ g : G, D.ρ g ((delta G x.right⁻¹ g - delta G 1 g) • d) = _
  simp only [sub_smul, map_sub, Finset.sum_sub_distrib]
  have h (a : G) : (∑ g : G, D.ρ g (delta G a g • d)) = D.ρ a d := by
    rw [Finset.sum_eq_single a]
    · rw [delta, Pi.single_eq_same, one_smul]
    · intro g _ hg
      rw [delta, Pi.single_eq_of_ne hg, zero_smul, map_zero]
    · simp
  rw [h, h, map_one, Module.End.one_apply]

end Langlands.NormalizedTwoCocycle.SplittingModule
