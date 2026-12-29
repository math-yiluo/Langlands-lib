import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexGLTranspose
import Langlands.Representation.Archimedean.ComplexStandardModuleConjugation

/-! # Field conjugation and conjugate inverse transpose on complex Hilbert GL blocks -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
  Langlands.LocalFactor.Archimedean
open ComplexConjugation
open scoped _root_.Matrix Matrix.Norms.Operator Manifold ContDiff TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe w
variable {n : ℕ} {ds : List ComplexCharacterData}
  {π : HilbertRepresentation.{0,w} (GeneralLinear n ℂ)}

local notation "I" => matrixModel ℂ n
local notation "K" => unitaryCompact ℂ n
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => GeneralLinear n ℂ

/-- Pullback by complex conjugation of the matrix entries. -/
def fieldConjugation (n : ℕ) : BlockChange ℂ n where
  α := glConj n
  surj := fun g => ⟨glConj n g, glConj_glConj g⟩
  smooth := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact (matrixConj n).contDiff.contMDiff.comp Units.contMDiff_val
  compact := glConj_mem_unitaryCompact
  χ := 1
  smoothχ := contMDiff_const
  norm := fun _ => norm_one
  trivial := fun _ => rfl

theorem fieldConjugation_differential (X : M) :
    mfderiv I I (fieldConjugation n).α 1 X = matrixConj n X := by
  refine differential_of_exp _ (fieldConjugation n).smooth X (matrixConj n X) ?_
  intro t
  apply Units.ext
  change matrixConj n (NormedSpace.exp (t • X)) = NormedSpace.exp (t • matrixConj n X)
  rw [← map_smul]
  have he (A : M) : matrixConj n A = Aᴴᵀ := rfl
  rw [he, he, ← Matrix.exp_conjTranspose, ← Matrix.exp_transpose]

private theorem conj_twice (c : ComplexCharacterData) : c.conj.conj = c := by
  rw [← characterOfParams_eta c.conj.conj]
  change characterOfParams (- -c.weight) c.exponent = c
  rw [neg_neg, characterOfParams_eta]

private theorem conj_list (ds : List ComplexCharacterData) :
    (ds.map ComplexCharacterData.conj).map ComplexCharacterData.conj = ds := by
  simp [List.map_map, Function.comp_def, conj_twice]

/-- The complex-linear pullback of functions to the standard module whose
characters are precomposed with complex conjugation. -/
def conjugateEquiv (n : ℕ) (ds : List ComplexCharacterData) :
    kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n) ≃ₗ[ℂ]
      kFiniteFunctions (complexStandardModule n (ds.map ComplexCharacterData.conj))
        (unitaryCompact ℂ n) where
  toLinearMap := (conjComp n).restrict fun _ hf => conjComp_mem_kFiniteFunctions hf
  invFun := fun v => ⟨conjComp n v.val, by
    have h := conjComp_mem_kFiniteFunctions v.property
    rwa [conj_list] at h⟩
  left_inv := fun v => Subtype.ext (conjComp_conjComp v.val)
  right_inv := fun v => Subtype.ext (conjComp_conjComp v.val)

private theorem conjugate_K (k : U) (v : kFiniteFunctions (complexStandardModule n ds) K) :
    complexStandardRep n (ds.map ComplexCharacterData.conj) k (conjugateEquiv n ds v) =
      conjugateEquiv n ds (complexStandardRep n ds ((fieldConjugation n).onK k) v) := by
  apply Subtype.ext
  funext g
  change v.val (glConj n (g * Unitary.toUnits k)) =
    v.val (glConj n g * Unitary.toUnits ((fieldConjugation n).onK k))
  rw [BlockChange.onK_units, map_mul]
  rfl

private theorem conjugate_X (X : M) (v : kFiniteFunctions (complexStandardModule n ds) K) :
    complexStandardLie n (ds.map ComplexCharacterData.conj) ((1 : ℂ) ⊗ₜ[ℝ] X)
        (conjugateEquiv n ds v) =
      conjugateEquiv n ds (complexStandardLie n ds
        ((1 : ℂ) ⊗ₜ[ℝ] (mfderiv I I (fieldConjugation n).α 1 X)) v) +
        Archimedean.rightDerivative I X (fieldConjugation n).χ 1 • conjugateEquiv n ds v := by
  have hc : Archimedean.rightDerivative I X (fieldConjugation n).χ 1 = 0 :=
    rightDerivative_trivial X
  rw [fieldConjugation_differential, hc, zero_smul, add_zero]
  apply Subtype.ext
  funext g
  change (principalSeriesLie ℂ n (complexPositionCharacter (ds.map ComplexCharacterData.conj))
      ((1 : ℂ) ⊗ₜ[ℝ] X) (conjugateEquiv n ds v)).val g =
    (principalSeriesLie ℂ n (complexPositionCharacter ds)
      ((1 : ℂ) ⊗ₜ[ℝ] matrixConj n X) v).val (glConj n g)
  rw [principalSeriesLie_one_tmul_apply_coe, principalSeriesLie_one_tmul_apply_coe]
  exact rightDerivative_conjComp (contMDiff_of_mem_kFiniteFunctions v.property) X g

theorem IsBoundedComplex.conjugate (h : IsBoundedComplex ds) :
    IsBoundedComplex (ds.map ComplexCharacterData.conj) := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact h d hd

set_option backward.isDefEq.respectTransparency true in
/-- Precompose the characters by field conjugation, negating the angular
weights and preserving the complex exponents. -/
theorem IsComplexHilbertParameter.conjugate (h : IsComplexHilbertParameter π ds)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) :
    IsComplexHilbertParameter ((fieldConjugation n).change π)
      (ds.map ComplexCharacterData.conj) := by
  have hr : ds.length = n := h.choose_spec.2.2.1
  have hl : (ds.map ComplexCharacterData.conj).length = n := by rw [List.length_map, hr]
  have ho : IsComplexLanglandsOrdered (ds.map ComplexCharacterData.conj) := by
    rw [IsComplexLanglandsOrdered, List.pairwise_map]
    exact h.choose_spec.2.2.2.1
  have hK := conjugate_K (ds := ds) (n := n)
  have hX := conjugate_X (ds := ds) (n := n)
  with_reducible
    exact @IsComplexHilbertParameter.change n π ds (ds.map ComplexCharacterData.conj)
      h hu hi (fieldConjugation n) hl ho (conjugateEquiv n ds) hK hX

/-- The signed change on a complex GL factor for a real unitary Levi. -/
theorem IsComplexHilbertParameter.conjugateTranspose (h : IsComplexHilbertParameter π ds)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) :
    IsComplexHilbertParameter ((complexTranspose n).change ((fieldConjugation n).change π))
      ((ds.map ComplexCharacterData.conj).reverse.map complexCharacterDataInv) :=
  (h.conjugate hu hi).transpose ((fieldConjugation n).unitary π hu)
    ((fieldConjugation n).irreducible π hi)

theorem conjugateTranspose_action (π : HilbertRepresentation.{0,w} (GeneralLinear n ℂ))
    (g : G) (v : π.Space) :
    ((complexTranspose n).change ((fieldConjugation n).change π)).action g v =
      π.action (star g)⁻¹ v := by
  change (1 : ℂ) • (1 : ℂ) • π.action (glConj n (ComplexReverseTwist.conjAut g)) v = _
  rw [one_smul, one_smul]
  have he : glConj n (ComplexReverseTwist.conjAut g) = (star g)⁻¹ := Units.ext rfl
  rw [he]

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
