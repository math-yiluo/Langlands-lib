import Langlands.Geometry.Building.UnramifiedAdditiveCosetDescent
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadIntegerGalois
import Langlands.Geometry.Building.TorusFiltration.GaloisStability
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.GroupScheme.Lie.TorusCentralizerSliceBaseChange
import Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension
import Langlands.GroupScheme.Torus.MultiplicativeTypeGeometry

/-! # Fixed classes of the minimal congruent Lie filtration come from the base field

For a torus `S` over a nonarchimedean local field `F` with maximal unramified extension `K`,
write `𝔱(K)_s` for the minimal congruent Lie filtration of `T = S_K`. If `X ∈ Lie(T)` satisfies
`σ X - X ∈ 𝔱(K)_s` for every `σ ∈ Aut(K/F)`, then `X + Y` is the base change of an element of
`Lie(S)` for some `Y ∈ 𝔱(K)_s`. This is the Lie-algebra half of the descent step at the end of
the proof of KP Theorem 13.5.1 (printed p. 476).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal ValuativeRel

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left]
    [IsAffine (torusUnramifiedBaseChange F S).X.left] (hS : IsTorus S.toGrp)

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "T" => torusUnramifiedBaseChange F S
local notation "hT" => IsTorus.baseChange hS

/-- The generic Lie algebra of `S_K` is the Lie kernel of `S` with coefficients in `K`, through
the pullback comparison. -/
def torusGenericLieKernel :
    GenericLie O (T).toGrp ≃+ Additive (lieKernel S.toGrp K) :=
  (GenericLie.equiv O (T).toGrp).toAddEquiv.trans
    (Lie.kernelBaseChangeLinearEquiv F K S.toGrp K).toAddEquiv

theorem torusGenericLieKernel_apply (x : GenericLie O (T).toGrp) :
    torusGenericLieKernel F S x =
      Lie.kernelBaseChangeLinearEquiv F K S.toGrp K (GenericLie.equiv O (T).toGrp x) :=
  rfl

theorem torusGenericLieKernel_smul (a : K) (x : GenericLie O (T).toGrp) :
    torusGenericLieKernel F S (a • x) = a • torusGenericLieKernel F S x :=
  (Lie.kernelBaseChangeLinearEquiv F K S.toGrp K).map_smul a (GenericLie.equiv O (T).toGrp x)

/-- The coefficient action on the generic Lie algebra is coefficient change on the Lie kernel
of `S`. -/
theorem torusGenericLieKernel_conjugate (σ : K ≃ₐ[F] K) (x : GenericLie O (T).toGrp) :
    torusGenericLieKernel F S (torusGenericLieConjugate F S σ x) =
      lieKernelMapLinear S.toGrp σ.toAlgHom (torusGenericLieKernel F S x) :=
  (Lie.kernelBaseChangeLinearEquiv F K S.toGrp K).apply_symm_apply _

theorem torusGenericLieConjugate_one (x : GenericLie O (T).toGrp) :
    torusGenericLieConjugate F S 1 x = x :=
  (torusGenericLieKernel F S).injective (by
    rw [torusGenericLieKernel_conjugate]
    exact Lie.kernelCoefficientMap_id S.toGrp _)

theorem torusGenericLieConjugate_mul (σ τ : K ≃ₐ[F] K) (x : GenericLie O (T).toGrp) :
    torusGenericLieConjugate F S (σ * τ) x =
      torusGenericLieConjugate F S σ (torusGenericLieConjugate F S τ x) :=
  (torusGenericLieKernel F S).injective <|
    (torusGenericLieKernel_conjugate F S (σ * τ) x).trans <|
      (Lie.kernelCoefficientMap_comp S.toGrp τ.toAlgHom σ.toAlgHom _).trans <|
        (congrArg (lieKernelMapLinear S.toGrp σ.toAlgHom)
          (torusGenericLieKernel_conjugate F S τ x).symm).trans
          (torusGenericLieKernel_conjugate F S σ _).symm

/-- Base change of generic Lie algebras, written through the Lie kernel of `S` over `K`. -/
theorem baseChangeMap_eq_torusGenericLieKernel_symm (Z : GenericLie 𝒪[F] S.toGrp) :
    GenericLie.baseChangeMap 𝒪[F] O K S.toGrp Z = (torusGenericLieKernel F S).symm
      (lieKernelMapLinear S.toGrp (Algebra.ofId F K) (GenericLie.equiv 𝒪[F] S.toGrp Z)) :=
  rfl

theorem torusGenericLieKernel_baseChangeMap (Z : GenericLie 𝒪[F] S.toGrp) :
    torusGenericLieKernel F S (GenericLie.baseChangeMap 𝒪[F] O K S.toGrp Z) =
      lieKernelMapLinear S.toGrp (Algebra.ofId F K) (GenericLie.equiv 𝒪[F] S.toGrp Z) :=
  (congrArg (torusGenericLieKernel F S) (baseChangeMap_eq_torusGenericLieKernel_symm F S Z)).trans
    ((torusGenericLieKernel F S).apply_symm_apply _)

/-- Base changes from `Lie(S)` are fixed by the coefficient action. -/
theorem torusGenericLieConjugate_baseChangeMap (σ : K ≃ₐ[F] K) (Z : GenericLie 𝒪[F] S.toGrp) :
    torusGenericLieConjugate F S σ (GenericLie.baseChangeMap 𝒪[F] O K S.toGrp Z) =
      GenericLie.baseChangeMap 𝒪[F] O K S.toGrp Z :=
  (torusGenericLieKernel F S).injective <|
    (torusGenericLieKernel_conjugate F S σ _).trans <|
      (congrArg (lieKernelMapLinear S.toGrp σ.toAlgHom)
        (torusGenericLieKernel_baseChangeMap F S Z)).trans <|
        (Lie.lieKernelMapLinear_base_fixed F K S.toGrp _ σ).trans
          (torusGenericLieKernel_baseChangeMap F S Z).symm

/-- Natural `K`-coordinates on the generic Lie algebra of `S_K`: the pullback comparison with
the Lie kernel of `S` over `K`, followed by the natural finite coordinates of `Lie(S)`. -/
def torusGenericLieCoordinates [LocallyOfFiniteType S.toGrp.X.hom] :
    GenericLie O (T).toGrp ≃+ (Fin (Module.finrank F (Additive (lieKernel S.toGrp F))) → K) :=
  (torusGenericLieKernel F S).trans
    ((Lie.finiteCoordinates S.toGrp).equiv (.of (CommRingCat.of F) K)).toAddEquiv

theorem torusGenericLieCoordinates_apply [LocallyOfFiniteType S.toGrp.X.hom]
    (x : GenericLie O (T).toGrp) :
    torusGenericLieCoordinates F S x =
      (Lie.finiteCoordinates S.toGrp).equiv (.of (CommRingCat.of F) K)
        (torusGenericLieKernel F S x) :=
  rfl

theorem torusGenericLieCoordinates_smul [LocallyOfFiniteType S.toGrp.X.hom] (a : K)
    (x : GenericLie O (T).toGrp) :
    torusGenericLieCoordinates F S (a • x) = a • torusGenericLieCoordinates F S x :=
  (torusGenericLieCoordinates_apply F S (a • x)).trans <|
    (congrArg ((Lie.finiteCoordinates S.toGrp).equiv (.of (CommRingCat.of F) K))
      (torusGenericLieKernel_smul F S a x)).trans
      (((Lie.finiteCoordinates S.toGrp).equiv (.of (CommRingCat.of F) K)).map_smul a
        (torusGenericLieKernel F S x))

theorem torusGenericLieCoordinates_conjugate [LocallyOfFiniteType S.toGrp.X.hom]
    (σ : K ≃ₐ[F] K) (x : GenericLie O (T).toGrp) :
    torusGenericLieCoordinates F S (torusGenericLieConjugate F S σ x) =
      fun i => σ (torusGenericLieCoordinates F S x i) :=
  (torusGenericLieCoordinates_apply F S _).trans <|
    (congrArg ((Lie.finiteCoordinates S.toGrp).equiv (.of (CommRingCat.of F) K))
      (torusGenericLieKernel_conjugate F S σ x)).trans
      ((Lie.finiteCoordinates S.toGrp).naturality
        (CommAlgCat.ofHom σ.toAlgHom :
          CommAlgCat.of (CommRingCat.of F) K ⟶ .of (CommRingCat.of F) K)
        (torusGenericLieKernel F S x))

/-- The coordinates of the minimal congruent Lie filtration are stable under multiplication by
squares of units of `K` of valuation one. -/
theorem exists_mem_minimalCongruentLie_coordinates_eq_unitSquare_smul
    [LocallyOfFiniteType S.toGrp.X.hom] (s : ℝ≥0) (c : Kˣ)
    (hc : MaximalUnramified.valuation F (c : K) = 1) (x : GenericLie O (T).toGrp)
    (hx : x ∈ minimalCongruentLie F T hT s) :
    ∃ y ∈ minimalCongruentLie F T hT s,
      torusGenericLieCoordinates F S y = (c : K) ^ 2 • torusGenericLieCoordinates F S x := by
  have hmem : (c : K) ^ 2 ∈ fixedFieldIntegers F := by
    apply (MaximalUnramified.mem_valuationSubring_iff F _).mp
    rw [Valuation.mem_valuationSubring_iff, map_pow, hc, one_pow]
  have hy : ((c : K) ^ 2) • x ∈ minimalCongruentLie F T hT s :=
    (minimalCongruentLie F T hT s).smul_mem (⟨(c : K) ^ 2, hmem⟩ : fixedFieldIntegers F) hx
  exact ⟨((c : K) ^ 2) • x, hy, torusGenericLieCoordinates_smul F S ((c : K) ^ 2) x⟩

/-- A vector of `Lie(S_K)` fixed by every coefficient automorphism is the base change of a
vector of `Lie(S)`. -/
theorem exists_baseChangeMap_eq_of_conjugate_fixed [LocallyOfFiniteType S.toGrp.X.hom]
    (W : GenericLie O (T).toGrp)
    (hW : ∀ σ : K ≃ₐ[F] K, torusGenericLieConjugate F S σ W = W) :
    ∃ Z : GenericLie 𝒪[F] S.toGrp, GenericLie.baseChangeMap 𝒪[F] O K S.toGrp Z = W := by
  have hfix : torusGenericLieKernel F S W ∈ Lie.coefficientFixedLie F K S.toGrp :=
    fun σ => (torusGenericLieKernel_conjugate F S σ W).symm.trans
      (congrArg (torusGenericLieKernel F S) (hW σ))
  refine Exists.elim (Lie.exists_lieKernelMapLinear_eq_of_fixed F K S.toGrp ⟨_, hfix⟩)
    (fun y hy => ⟨(GenericLie.equiv 𝒪[F] S.toGrp).symm y, ?_⟩)
  have hy' : lieKernelMapLinear S.toGrp (Algebra.ofId F K) y = torusGenericLieKernel F S W := hy
  exact (baseChangeMap_eq_torusGenericLieKernel_symm F S _).trans <|
    (congrArg (fun v => (torusGenericLieKernel F S).symm
      (lieKernelMapLinear S.toGrp (Algebra.ofId F K) v))
      ((GenericLie.equiv 𝒪[F] S.toGrp).apply_symm_apply y)).trans <|
      (congrArg (torusGenericLieKernel F S).symm hy').trans
        ((torusGenericLieKernel F S).symm_apply_apply W)

/-- **Fixed classes of `Lie(T) / 𝔱(K)_s` have base-field representatives.** If
`σ X - X ∈ 𝔱(K)_s` for every `σ ∈ Aut(K/F)`, where `σ` acts on `Lie(S_K)` through the
coefficients (`torusGenericLieConjugate`), then `X + Y` is the base change of an element of
`Lie(S)` for some `Y ∈ 𝔱(K)_s`. -/
theorem exists_mem_minimalCongruentLie_add_eq_baseChangeMap (s : ℝ≥0)
    (X : GenericLie O (T).toGrp)
    (hX : ∀ σ : K ≃ₐ[F] K, torusGenericLieConjugate F S σ X - X ∈ minimalCongruentLie F T hT s) :
    ∃ Y ∈ minimalCongruentLie F T hT s, ∃ Z : GenericLie 𝒪[F] S.toGrp,
      GenericLie.baseChangeMap 𝒪[F] O K S.toGrp Z = X + Y :=
  have : LocallyOfFiniteType S.toGrp.X.hom := hS.isMultiplicativeType.locallyOfFiniteType
  Exists.elim (MaximalUnramified.exists_add_fixed_of_unitSquare_scaling
    (fun σ => (torusGenericLieConjugate F S σ).toAddMonoidHom)
    (torusGenericLieConjugate_one F S) (torusGenericLieConjugate_mul F S)
    (minimalCongruentLie F T hT s).toAddSubgroup
    (fun σ _ hx => minimalCongruentLie_mem_galois F S hS
      minimalCongruentUnramifiedDescentStatement s σ hx)
    (torusGenericLieCoordinates F S).toAddMonoidHom (torusGenericLieCoordinates F S).injective
    (torusGenericLieCoordinates_conjugate F S)
    (exists_mem_minimalCongruentLie_coordinates_eq_unitSquare_smul F S hS s) X hX)
    (fun Y hY => ⟨Y, hY.1, exists_baseChangeMap_eq_of_conjugate_fixed F S (X + Y) hY.2⟩)

end Langlands.Geometry.Building
