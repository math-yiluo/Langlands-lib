import Langlands.Shimura.PEL.HarrisKottwitzMatrixProductLie
import Langlands.Shimura.PEL.HarrisKottwitzMatrixInfinitesimalCharacter

/-! # The infinitesimal character of the product realization -/

noncomputable section

open Langlands.Archimedean
open scoped Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Shimura.KottwitzReal

universe u h a

section Algebra

variable {𝔩 : Type*} [LieRing 𝔩] [LieAlgebra ℂ 𝔩]

/-- The universal enveloping lift commutes with composition by an algebra homomorphism. -/
theorem universalEnvelopingLift_algHom_comp {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B]
    [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (f : 𝔩 →ₗ⁅ℂ⁆ A) :
    UniversalEnvelopingAlgebra.lift ℂ (φ.toLieHom.comp f) =
      φ.comp (UniversalEnvelopingAlgebra.lift ℂ f) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply]

/-- Composing the second action with a unital algebra homomorphism of endomorphism algebras
preserves a common infinitesimal character. -/
theorem hasCommonInfinitesimalCharacter_algHom_comp {V₀ V W : Type*}
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ξ : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V₀) (f : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (φ : Module.End ℂ V →ₐ[ℂ] Module.End ℂ W) (h : HasCommonInfinitesimalCharacter ξ f) :
    HasCommonInfinitesimalCharacter ξ (φ.toLieHom.comp f) := by
  intro z
  obtain ⟨c, h1, h2⟩ := h z
  refine ⟨c, h1, ?_⟩
  rw [universalEnvelopingLift_algHom_comp, AlgHom.comp_apply, h2, map_smul, map_one]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (m : ℕ)

/-- The coordinatewise action `a ↦ (f ↦ a ∘ f)` of the endomorphisms of `V` on `m`-tuples. -/
def coordinateEndAlgHom : Module.End ℂ V →ₐ[ℂ] Module.End ℂ (Fin m → V) where
  toFun a := LinearMap.compLeft a (Fin m)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem coordinateEndAlgHom_apply (a : Module.End ℂ V) (f : Fin m → V) (i : Fin m) :
    coordinateEndAlgHom m a f i = a (f i) :=
  rfl

/-- The operator `f ↦ (i ↦ ∑ₗ B i l • f l)` of a complex matrix on `m`-tuples of vectors. -/
def matrixTupleOperator (B : Matrix (Fin m) (Fin m) ℂ) : Module.End ℂ (Fin m → V) where
  toFun f i := ∑ l, B i l • f l
  map_add' f g := by
    funext i
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _

theorem matrixTupleOperator_apply (B : Matrix (Fin m) (Fin m) ℂ) (f : Fin m → V) (i : Fin m) :
    matrixTupleOperator m B f i = ∑ l, B i l • f l :=
  rfl

/-- The action of complex `m × m` matrices on `m`-tuples of vectors of `V`. -/
def matrixTupleAlgHom : Matrix (Fin m) (Fin m) ℂ →ₐ[ℂ] Module.End ℂ (Fin m → V) where
  toFun B := matrixTupleOperator m B
  map_one' := by
    apply LinearMap.ext
    intro f
    funext i
    simp [matrixTupleOperator_apply, Matrix.one_apply, ite_smul]
  map_mul' B C := by
    apply LinearMap.ext
    intro f
    funext i
    simp only [Module.End.mul_apply, matrixTupleOperator_apply]
    exact sum_matrix_mul_smul B C f i
  map_zero' := by
    apply LinearMap.ext
    intro f
    funext i
    simp [matrixTupleOperator_apply]
  map_add' B C := by
    apply LinearMap.ext
    intro f
    funext i
    simp [matrixTupleOperator_apply, add_smul, Finset.sum_add_distrib]
  commutes' c := by
    apply LinearMap.ext
    intro f
    funext i
    simp [matrixTupleOperator_apply, Matrix.algebraMap_matrix_apply, ite_smul,
      Module.algebraMap_end_apply]

theorem matrixTupleAlgHom_apply (B : Matrix (Fin m) (Fin m) ℂ) (f : Fin m → V) (i : Fin m) :
    matrixTupleAlgHom m B f i = ∑ l, B i l • f l :=
  rfl

end Algebra

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)

theorem harrisMatrixPlaceLie_apply (i : I) (X : Matrix (Fin n) (Fin n) ℂ) :
    harrisMatrixPlaceLie n I i X =
      HarrisUnitaryLieAlgebra.mk
        (Pi.single i (Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n)) X)) :=
  rfl

/-- The distinguished place of the full Lie algebra is the factor inclusion of the distinguished
place of the factor. -/
theorem harrisFactorLieInclusion_comp_harrisMatrixPlaceLie :
    (harrisFactorLieInclusion n d).comp (harrisMatrixPlaceLie n Unit ()) =
      harrisMatrixPlaceLie n I d := by
  apply LieHom.ext
  intro X
  rw [LieHom.comp_apply, harrisMatrixPlaceLie_apply, harrisMatrixPlaceLie_apply]
  change HarrisUnitaryLieAlgebra.mk
    (Pi.single d ((Pi.single () _ : Unit → Matrix (Fin n) (Fin n) ℂ) ())) = _
  simp only [Pi.single_eq_same, Function.update_self]

theorem harrisFactorLieProjection_harrisMatrixPlaceLie (X : Matrix (Fin n) (Fin n) ℂ) :
    harrisFactorLieProjection n d (harrisMatrixPlaceLie n I d X) =
      harrisMatrixPlaceLie n Unit () X := by
  rw [harrisMatrixPlaceLie_apply, harrisMatrixPlaceLie_apply]
  apply HarrisUnitaryLieAlgebra.ext
  funext u
  cases u
  change (Pi.single d _ : I → Matrix (Fin n) (Fin n) ℂ) d =
    (Pi.single () _ : Unit → Matrix (Fin n) (Fin n) ℂ) ()
  simp only [Pi.single_eq_same, Function.update_self]

theorem harrisFactorLieProjection_harrisMatrixPlaceLie_of_ne {i : I} (hi : i ≠ d)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    harrisFactorLieProjection n d (harrisMatrixPlaceLie n I i X) = 0 := by
  rw [harrisMatrixPlaceLie_apply]
  apply HarrisUnitaryLieAlgebra.ext
  funext u
  change (Pi.single i _ : I → Matrix (Fin n) (Fin n) ℂ) d = (0 : Matrix (Fin n) (Fin n) ℂ)
  exact Pi.single_eq_of_ne hi.symm _

variable (R : HarrisMatrixRealRepresentation.{0,h} n Unit ()) {m : ℕ}
  (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)
  (dτ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ)

local notation "Φ" => harrisMatrixProductFiniteEquiv n d R τ

/-- At the distinguished place, the product Lie action is `1 ⊗ R` when `dτ` vanishes on the
distinguished factor. -/
theorem harrisMatrixProductLie_comp_distinguishedPlace
    (hd : ∀ X, dτ (harrisFactorLieInclusion n d X) = 0) :
    (harrisMatrixProductLie n d R τ dτ).comp (harrisMatrixPlaceLie n I d) =
      (((Φ).symm.conjAlgEquiv ℂ).toAlgHom.comp (coordinateEndAlgHom m)).toLieHom.comp
        (R.lie.comp (harrisMatrixPlaceLie n Unit ())) := by
  apply LieHom.ext
  intro X
  apply LinearMap.ext
  intro x
  apply (Φ).injective
  funext j
  have h0 : dτ (harrisMatrixPlaceLie n I d X) = 0 := by
    rw [← harrisFactorLieInclusion_comp_harrisMatrixPlaceLie n d]
    exact hd _
  rw [LieHom.comp_apply, harrisMatrixProductFinite_coord_lie, h0,
    harrisFactorLieProjection_harrisMatrixPlaceLie]
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  rfl

/-- Away from the distinguished place, the product Lie action is `dτ ⊗ 1`. -/
theorem harrisMatrixProductLie_comp_place_of_ne {i : I} (hi : i ≠ d) :
    (harrisMatrixProductLie n d R τ dτ).comp (harrisMatrixPlaceLie n I i) =
      (((Φ).symm.conjAlgEquiv ℂ).toAlgHom.comp
        ((matrixTupleAlgHom m).comp (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin m)).symm.toAlgHom)).toLieHom.comp
        ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin m)).toAlgHom.toLieHom.comp
          (dτ.comp (harrisMatrixPlaceLie n I i))) := by
  apply LieHom.ext
  intro X
  apply LinearMap.ext
  intro x
  apply (Φ).injective
  funext j
  rw [LieHom.comp_apply, harrisMatrixProductFinite_coord_lie,
    harrisFactorLieProjection_harrisMatrixPlaceLie_of_ne n d hi, map_zero,
    LinearMap.zero_apply, zero_add]
  simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply]
  rfl

/-- The product realization has the infinitesimal character of `ξ` when `R` has that of the
restriction of `ξ` to the distinguished factor, `dτ` vanishes on the distinguished factor, and at
every other place `dτ` has the infinitesimal character of `ξ`. -/
def HarrisMatrixProductInfinitesimalStatement [Finite I] {V₀ : Type a} [AddCommGroup V₀]
    [Module ℂ V₀] (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V₀) : Prop :=
  (∀ X, dτ (harrisFactorLieInclusion n d X) = 0) →
    HasCommonInfinitesimalCharacter (ξ.comp (harrisFactorLieInclusion n d)) R.lie →
    (∀ i, i ≠ d → HasCommonInfinitesimalCharacter (ξ.comp (harrisMatrixPlaceLie n I i))
      ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin m)).toAlgHom.toLieHom.comp
        (dτ.comp (harrisMatrixPlaceLie n I i)))) →
    HasCommonInfinitesimalCharacter ξ (harrisMatrixProductLie n d R τ dτ)

theorem harrisMatrixProductInfinitesimal_statement [Finite I] {V₀ : Type a} [AddCommGroup V₀]
    [Module ℂ V₀] (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V₀) :
    HarrisMatrixProductInfinitesimalStatement n d R τ dτ ξ := by
  intro hd hR hτ
  let _ : Fintype I := Fintype.ofFinite I
  refine (hasCommonInfinitesimalCharacter_iff_harrisMatrixPlace n I ξ _).mpr fun i => ?_
  by_cases hi : i = d
  · subst hi
    have hR' := (hasCommonInfinitesimalCharacter_iff_harrisMatrixPlace n Unit
      (ξ.comp (harrisFactorLieInclusion n i)) R.lie).mp hR ()
    have hR'' : HasCommonInfinitesimalCharacter (ξ.comp (harrisMatrixPlaceLie n I i))
        (R.lie.comp (harrisMatrixPlaceLie n Unit ())) := by
      rw [← harrisFactorLieInclusion_comp_harrisMatrixPlaceLie n i]
      exact hR'
    rw [harrisMatrixProductLie_comp_distinguishedPlace n i R τ dτ hd]
    exact hasCommonInfinitesimalCharacter_algHom_comp _ _ _ hR''
  · rw [harrisMatrixProductLie_comp_place_of_ne n d R τ dτ hi]
    exact hasCommonInfinitesimalCharacter_algHom_comp _ _ _ (hτ i hi)

end Langlands.Shimura.KottwitzReal
