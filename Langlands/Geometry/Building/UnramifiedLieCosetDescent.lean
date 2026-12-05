import Langlands.Geometry.Building.UnramifiedAdditiveCosetDescent
import Langlands.GroupScheme.IntegralModel.LieCoefficientConjugation
import Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.Geometry.FormalGroup.CompletedUnramifiedFrobenius

/-! # Fixed classes of unramified Lie lattices come from the base field

Let `G` be an affine group scheme over a nonarchimedean local field `F`, `K` the maximal
unramified extension of `F` and `𝒢` an integral model of `G` over `𝒪[F]`. The group
`Aut(K/F)` acts on `Lie(G_K)` through the coefficients (`unramifiedGenericLieConjugate`), and the
Lie lattice `Lie(𝒢_{𝒪_K})` of the base change of `𝒢` to the integers of `K` is stable under this
action. If `X ∈ Lie(G_K)` satisfies `σ X - X ∈ Lie(𝒢_{𝒪_K})` for every `σ`, then `X + Y` is the
base change of an element of `Lie(G)` for some `Y ∈ Lie(𝒢_{𝒪_K})`, provided `G` is locally of
finite type. This supplies the fixed representatives on the Lie side of the descent step in KP
Theorem 13.5.1 (printed p. 476).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj NNReal ValuativeRel

namespace Langlands

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "G_K" => baseChanged F (inertiaFixedField F) G

private local instance : Algebra ↥𝒪[F] O :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsScalarTower ↥𝒪[F] O K :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

namespace Geometry.Building

/-- The coefficient action of `σ ∈ Aut(K/F)` on the generic Lie algebra of `G_K` transports the
canonical semilinear Galois map `Lie.baseChangeGaloisEquiv` to `GenericLie`. -/
def unramifiedGenericLieConjugate (σ : K ≃ₐ[F] K) :
    GenericLie O G_K ≃+ GenericLie O G_K :=
  (GenericLie.equiv O G_K).toAddEquiv.trans
    ((Lie.baseChangeGaloisEquiv F K G σ).toAddEquiv.trans
      (GenericLie.equiv O G_K).symm.toAddEquiv)

theorem unramifiedGenericLieConjugate_apply (σ : K ≃ₐ[F] K) (X : GenericLie O G_K) :
    unramifiedGenericLieConjugate F G σ X =
      (GenericLie.equiv O G_K).symm
        (Lie.baseChangeGaloisEquiv F K G σ (GenericLie.equiv O G_K X)) :=
  rfl

/-- The generic Lie algebra of `G_K` is the Lie kernel of `G` with coefficients in `K`, through
the pullback comparison. -/
def unramifiedGenericLieKernel :
    GenericLie O G_K ≃+ Additive (lieKernel G K) :=
  (GenericLie.equiv O G_K).toAddEquiv.trans
    (Lie.kernelBaseChangeLinearEquiv F K G K).toAddEquiv

theorem unramifiedGenericLieKernel_apply (x : GenericLie O G_K) :
    unramifiedGenericLieKernel F G x =
      Lie.kernelBaseChangeLinearEquiv F K G K (GenericLie.equiv O G_K x) :=
  rfl

theorem unramifiedGenericLieKernel_smul (a : K) (x : GenericLie O G_K) :
    unramifiedGenericLieKernel F G (a • x) = a • unramifiedGenericLieKernel F G x :=
  (Lie.kernelBaseChangeLinearEquiv F K G K).map_smul a (GenericLie.equiv O G_K x)

/-- The coefficient action on the generic Lie algebra is coefficient change on the Lie kernel
of `G`. -/
theorem unramifiedGenericLieKernel_conjugate (σ : K ≃ₐ[F] K) (x : GenericLie O G_K) :
    unramifiedGenericLieKernel F G (unramifiedGenericLieConjugate F G σ x) =
      lieKernelMapLinear G σ.toAlgHom (unramifiedGenericLieKernel F G x) :=
  (Lie.kernelBaseChangeLinearEquiv F K G K).apply_symm_apply _

theorem unramifiedGenericLieConjugate_one (x : GenericLie O G_K) :
    unramifiedGenericLieConjugate F G 1 x = x :=
  (unramifiedGenericLieKernel F G).injective (by
    rw [unramifiedGenericLieKernel_conjugate]
    exact Lie.kernelCoefficientMap_id G _)

theorem unramifiedGenericLieConjugate_mul (σ τ : K ≃ₐ[F] K) (x : GenericLie O G_K) :
    unramifiedGenericLieConjugate F G (σ * τ) x =
      unramifiedGenericLieConjugate F G σ (unramifiedGenericLieConjugate F G τ x) :=
  (unramifiedGenericLieKernel F G).injective <|
    (unramifiedGenericLieKernel_conjugate F G (σ * τ) x).trans <|
      (Lie.kernelCoefficientMap_comp G τ.toAlgHom σ.toAlgHom _).trans <|
        (congrArg (lieKernelMapLinear G σ.toAlgHom)
          (unramifiedGenericLieKernel_conjugate F G τ x).symm).trans
          (unramifiedGenericLieKernel_conjugate F G σ _).symm

/-- Base change of generic Lie algebras, written through the Lie kernel of `G` over `K`. -/
theorem baseChangeMap_eq_unramifiedGenericLieKernel_symm (Z : GenericLie 𝒪[F] G) :
    GenericLie.baseChangeMap 𝒪[F] O K G Z = (unramifiedGenericLieKernel F G).symm
      (lieKernelMapLinear G (Algebra.ofId F K) (GenericLie.equiv 𝒪[F] G Z)) :=
  rfl

theorem unramifiedGenericLieKernel_baseChangeMap (Z : GenericLie 𝒪[F] G) :
    unramifiedGenericLieKernel F G (GenericLie.baseChangeMap 𝒪[F] O K G Z) =
      lieKernelMapLinear G (Algebra.ofId F K) (GenericLie.equiv 𝒪[F] G Z) :=
  (congrArg (unramifiedGenericLieKernel F G)
    (baseChangeMap_eq_unramifiedGenericLieKernel_symm F G Z)).trans
    ((unramifiedGenericLieKernel F G).apply_symm_apply _)

/-- Base changes from `Lie(G)` are fixed by the coefficient action. -/
theorem unramifiedGenericLieConjugate_baseChangeMap (σ : K ≃ₐ[F] K)
    (Z : GenericLie 𝒪[F] G) :
    unramifiedGenericLieConjugate F G σ (GenericLie.baseChangeMap 𝒪[F] O K G Z) =
      GenericLie.baseChangeMap 𝒪[F] O K G Z :=
  (unramifiedGenericLieKernel F G).injective <|
    (unramifiedGenericLieKernel_conjugate F G σ _).trans <|
      (congrArg (lieKernelMapLinear G σ.toAlgHom)
        (unramifiedGenericLieKernel_baseChangeMap F G Z)).trans <|
        (Lie.lieKernelMapLinear_base_fixed F K G _ σ).trans
          (unramifiedGenericLieKernel_baseChangeMap F G Z).symm

/-- A vector of `Lie(G_K)` fixed by every coefficient automorphism is the base change of a
vector of `Lie(G)`. -/
theorem exists_baseChangeMap_eq_of_unramifiedGenericLieConjugate_fixed
    [LocallyOfFiniteType G.X.hom] (W : GenericLie O G_K)
    (hW : ∀ σ : K ≃ₐ[F] K, unramifiedGenericLieConjugate F G σ W = W) :
    ∃ Z : GenericLie 𝒪[F] G, GenericLie.baseChangeMap 𝒪[F] O K G Z = W := by
  have hfix : unramifiedGenericLieKernel F G W ∈ Lie.coefficientFixedLie F K G :=
    fun σ => (unramifiedGenericLieKernel_conjugate F G σ W).symm.trans
      (congrArg (unramifiedGenericLieKernel F G) (hW σ))
  refine Exists.elim (Lie.exists_lieKernelMapLinear_eq_of_fixed F K G ⟨_, hfix⟩)
    (fun y hy => ⟨(GenericLie.equiv 𝒪[F] G).symm y, ?_⟩)
  have hy' : lieKernelMapLinear G (Algebra.ofId F K) y = unramifiedGenericLieKernel F G W := hy
  exact (baseChangeMap_eq_unramifiedGenericLieKernel_symm F G _).trans <|
    (congrArg (fun v => (unramifiedGenericLieKernel F G).symm
      (lieKernelMapLinear G (Algebra.ofId F K) v))
      ((GenericLie.equiv 𝒪[F] G).apply_symm_apply y)).trans <|
      (congrArg (unramifiedGenericLieKernel F G).symm hy').trans
        ((unramifiedGenericLieKernel F G).symm_apply_apply W)

/-- The `K`-coordinates on the generic Lie algebra of `G_K` compose the pullback comparison with
the Lie kernel of `G` over `K` and the natural finite coordinates of `Lie(G)`. -/
def unramifiedGenericLieCoordinates [LocallyOfFiniteType G.X.hom] :
    GenericLie O G_K ≃+ (Fin (Module.finrank F (Additive (lieKernel G F))) → K) :=
  (unramifiedGenericLieKernel F G).trans
    ((Lie.finiteCoordinates G).equiv (.of (CommRingCat.of F) K)).toAddEquiv

theorem unramifiedGenericLieCoordinates_apply [LocallyOfFiniteType G.X.hom]
    (x : GenericLie O G_K) :
    unramifiedGenericLieCoordinates F G x =
      (Lie.finiteCoordinates G).equiv (.of (CommRingCat.of F) K)
        (unramifiedGenericLieKernel F G x) :=
  rfl

theorem unramifiedGenericLieCoordinates_smul [LocallyOfFiniteType G.X.hom] (a : K)
    (x : GenericLie O G_K) :
    unramifiedGenericLieCoordinates F G (a • x) = a • unramifiedGenericLieCoordinates F G x :=
  (unramifiedGenericLieCoordinates_apply F G (a • x)).trans <|
    (congrArg ((Lie.finiteCoordinates G).equiv (.of (CommRingCat.of F) K))
      (unramifiedGenericLieKernel_smul F G a x)).trans
      (((Lie.finiteCoordinates G).equiv (.of (CommRingCat.of F) K)).map_smul a
        (unramifiedGenericLieKernel F G x))

theorem unramifiedGenericLieCoordinates_conjugate [LocallyOfFiniteType G.X.hom]
    (σ : K ≃ₐ[F] K) (x : GenericLie O G_K) :
    unramifiedGenericLieCoordinates F G (unramifiedGenericLieConjugate F G σ x) =
      fun i => σ (unramifiedGenericLieCoordinates F G x i) :=
  (unramifiedGenericLieCoordinates_apply F G _).trans <|
    (congrArg ((Lie.finiteCoordinates G).equiv (.of (CommRingCat.of F) K))
      (unramifiedGenericLieKernel_conjugate F G σ x)).trans
      ((Lie.finiteCoordinates G).naturality
        (CommAlgCat.ofHom σ.toAlgHom :
          CommAlgCat.of (CommRingCat.of F) K ⟶ .of (CommRingCat.of F) K)
        (unramifiedGenericLieKernel F G x))

private theorem integerConjugation_commutes (σ : K ≃ₐ[F] K) :
    (algebraMap O K).comp (fixedFieldIntegerAlgAut F σ).toRingHom =
      σ.toRingHom.comp (algebraMap O K) :=
  RingHom.ext (fun x =>
    Langlands.GroupScheme.Descent.FiniteUnramified.fixedFieldIntegerAut_coe F σ x)

end Geometry.Building

namespace GroupScheme.IntegralModel

open Langlands.Geometry.Building

variable {F G}

/-- **Galois stability of unramified Lie lattices.** For an integral model `𝒢` of `G` over
`𝒪[F]`, the Lie lattice of its base change to the integers of `K` is stable under the
coefficient action of `Aut(K/F)` on `Lie(G_K)`. -/
theorem unramifiedGenericLieConjugate_mem_lieLattice (M : IntegralModel ↥𝒪[F] F G)
    (σ : K ≃ₐ[F] K) {X : GenericLie O G_K} (hX : X ∈ M.baseChangeUnramified.lieLattice) :
    unramifiedGenericLieConjugate F G σ X ∈ M.baseChangeUnramified.lieLattice := by
  obtain ⟨Y, rfl⟩ := (M.baseChangeUnramified.mem_lieLattice _).mp hX
  rw [unramifiedGenericLieConjugate_apply]
  exact (M.baseChangeUnramified.mem_lieLattice _).mpr
    ⟨M.coefficientConjugateLie O K (fixedFieldIntegerAlgAut F σ) Y,
      M.lieMap_coefficientConjugateLie O K (fixedFieldIntegerAlgAut F σ) σ
        (integerConjugation_commutes F σ) Y⟩

/-- The Lie lattice `Lie(𝒢_{𝒪_K})` is stable, in the natural `K`-coordinates of `Lie(G_K)`,
under multiplication by the square of a unit of valuation one; this is the scaling hypothesis of
`MaximalUnramified.exists_add_fixed_of_unitSquare_scaling`. -/
theorem exists_mem_lieLattice_coordinates_eq_unitSquare_smul [LocallyOfFiniteType G.X.hom]
    (M : IntegralModel ↥𝒪[F] F G) (c : Kˣ)
    (hc : MaximalUnramified.valuation F (c : K) = 1) (x : GenericLie O G_K)
    (hx : x ∈ M.baseChangeUnramified.lieLattice) :
    ∃ y ∈ M.baseChangeUnramified.lieLattice,
      unramifiedGenericLieCoordinates F G y =
        (c : K) ^ 2 • unramifiedGenericLieCoordinates F G x := by
  have hmem : (c : K) ^ 2 ∈ fixedFieldIntegers F := by
    apply (MaximalUnramified.mem_valuationSubring_iff F _).mp
    rw [Valuation.mem_valuationSubring_iff, map_pow, hc, one_pow]
  have hy : ((c : K) ^ 2) • x ∈ M.baseChangeUnramified.lieLattice :=
    M.baseChangeUnramified.lieLattice.smul_mem (⟨(c : K) ^ 2, hmem⟩ : fixedFieldIntegers F) hx
  exact ⟨((c : K) ^ 2) • x, hy, unramifiedGenericLieCoordinates_smul F G ((c : K) ^ 2) x⟩

/-- **Fixed classes of `Lie(G_K) / Lie(𝒢_{𝒪_K})` have base-field representatives.** Let `G` be
an affine group over `F`, locally of finite type, and `𝒢` an integral model of `G` over `𝒪[F]`.
If `σ X - X ∈ Lie(𝒢_{𝒪_K})` for every `σ ∈ Aut(K/F)`, where `σ` acts on `Lie(G_K)` through the
coefficients, then `X + Y` is the base change of an element of `Lie(G)` for some
`Y ∈ Lie(𝒢_{𝒪_K})`. -/
theorem exists_mem_baseChangeUnramified_lieLattice_add_eq_baseChangeMap
    [LocallyOfFiniteType G.X.hom] (M : IntegralModel ↥𝒪[F] F G) (X : GenericLie O G_K)
    (hX : ∀ σ : K ≃ₐ[F] K,
      unramifiedGenericLieConjugate F G σ X - X ∈ M.baseChangeUnramified.lieLattice) :
    ∃ Y ∈ M.baseChangeUnramified.lieLattice, ∃ Z : GenericLie 𝒪[F] G,
      GenericLie.baseChangeMap 𝒪[F] O K G Z = X + Y :=
  Exists.elim (MaximalUnramified.exists_add_fixed_of_unitSquare_scaling
    (fun σ => (unramifiedGenericLieConjugate F G σ).toAddMonoidHom)
    (unramifiedGenericLieConjugate_one F G) (unramifiedGenericLieConjugate_mul F G)
    M.baseChangeUnramified.lieLattice.toAddSubgroup
    (fun σ _ hx => M.unramifiedGenericLieConjugate_mem_lieLattice σ hx)
    (unramifiedGenericLieCoordinates F G).toAddMonoidHom
    (unramifiedGenericLieCoordinates F G).injective
    (unramifiedGenericLieCoordinates_conjugate F G)
    (fun c hc x hx => M.exists_mem_lieLattice_coordinates_eq_unitSquare_smul c hc x hx)
    X hX)
    (fun Y hY => ⟨Y, hY.1,
      exists_baseChangeMap_eq_of_unramifiedGenericLieConjugate_fixed F G (X + Y) hY.2⟩)

end GroupScheme.IntegralModel

end Langlands
