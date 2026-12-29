import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexGLTwist
import Langlands.Representation.Archimedean.ComplexTransposeStandardDuality

/-! # Transpose-inverse pullback of complex Hilbert GL parameters -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
  Langlands.LocalFactor.Archimedean
open scoped _root_.Matrix Matrix.Norms.Operator Manifold ContDiff TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe w
variable {n : ℕ}

section General

variable {F : Type} [RCLike F]

local notation "I" => matrixModel F n
local notation "G" => GeneralLinear n F
local notation "M" => Matrix (Fin n) (Fin n) F

/-- Compute a substitution's differential at the identity from its action on
one-parameter subgroups. -/
theorem differential_of_exp (α : G →* G) (hα : ContMDiff I I ∞ α)
    (X Y : M) (he : ∀ t, α (generalLinearRealExp F n X t) = generalLinearRealExp F n Y t) :
    mfderiv I I α 1 X = Y := by
  have eq : α ∘ generalLinearRealExp F n X = generalLinearRealExp F n Y := funext he
  have h := mfderiv_comp (0 : ℝ)
    (g := α) (f := generalLinearRealExp F n X)
    (hα.mdifferentiableAt (by simp))
    (hasMFDerivAt_generalLinearRealExp F n X).mdifferentiableAt
  rw [eq, (hasMFDerivAt_generalLinearRealExp F n Y).mfderiv,
    (hasMFDerivAt_generalLinearRealExp F n X).mfderiv] at h
  have h1 := DFunLike.congr_fun h (1 : ℝ)
  change (1 : ℝ) • Y = mfderiv I I α (generalLinearRealExp F n X 0) ((1 : ℝ) • X) at h1
  rw [generalLinearRealExp_zero, one_smul, one_smul] at h1
  exact h1.symm

theorem rightDerivative_trivial (X : M) :
    Archimedean.rightDerivative I X (fun _ : G => (1 : ℂ)) 1 = 0 := by
  change mfderiv I 𝓘(ℝ, ℂ) (fun _ : G => (1 : ℂ)) 1 X = 0
  rw [mfderiv_const]
  rfl

end General

open ComplexReverseTwist ComplexTransposeStandardDuality

local notation "I" => matrixModel ℂ n
local notation "K" => unitaryCompact ℂ n
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "M" => Matrix (Fin n) (Fin n) ℂ

theorem complex_transpose_smooth :
    ContMDiff I I ∞ (conjAut (n := n)) := by
  have ht : ContMDiff I I ∞ (transposeGL (n := n)) := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact ((Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℂ).toContinuousLinearEquiv :
      M →L[ℝ] M).contDiff.contMDiff.comp Units.contMDiff_val
  exact ht.inv

/-- The substitution `g ↦ (gᵀ)⁻¹` with trivial scalar character. -/
def complexTranspose (n : ℕ) : BlockChange ℂ n where
  α := conjAut
  surj := fun g => ⟨conjAut g, conjAut_conjAut g⟩
  smooth := complex_transpose_smooth
  compact := conjAut_mem
  χ := 1
  smoothχ := contMDiff_const
  norm := fun _ => norm_one
  trivial := fun _ => rfl

theorem complexTranspose_onK (k : U) :
    (complexTranspose n).onK k = compactIota ℂ n k := by
  apply Subtype.ext
  exact congrArg Units.val (toUnits_compactIota k).symm

theorem complexTranspose_differential (X : M) :
    mfderiv I I (complexTranspose n).α 1 X = -Xᵀ := by
  refine differential_of_exp _ (complexTranspose n).smooth X (-Xᵀ) ?_
  intro t
  apply Units.ext
  change (NormedSpace.exp (-(t • X)))ᵀ = NormedSpace.exp (t • -Xᵀ)
  rw [← Matrix.exp_transpose, Matrix.transpose_neg, Matrix.transpose_smul, smul_neg]

variable {ds : List ComplexCharacterData}

theorem complex_inverse_positions (hr : ds.length = n) (i : Fin n) (z : ℂˣ) :
    complexPositionCharacter (ds.reverse.map complexCharacterDataInv) i z =
      complexPositionCharacter ds (Fin.rev i) z⁻¹ := by
  simpa only [List.reverse_reverse] using
    reverse_inverse_character ds.reverse (List.length_reverse.trans hr) i z

theorem complex_inverse_order (ho : IsComplexLanglandsOrdered ds) :
    IsComplexLanglandsOrdered (ds.reverse.map complexCharacterDataInv) := by
  rw [IsComplexLanglandsOrdered, List.pairwise_map, List.pairwise_reverse]
  exact ho.imp fun {x y} hxy => by
    change (-x.exponent).re ≤ (-y.exponent).re
    simpa only [Complex.neg_re, neg_le_neg_iff] using hxy

theorem IsBoundedComplex.transpose (h : IsBoundedComplex ds) :
    IsBoundedComplex (ds.reverse.map complexCharacterDataInv) := by
  intro d hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
  change (-c.exponent).re = 0
  rw [Complex.neg_re, h c (List.mem_reverse.mp hc), neg_zero]

private def transposeEquiv (hr : ds.length = n) :=
  @ComplexTransposeStandardDuality.twistEquiv n (complexPositionCharacter ds)
    (complexPositionCharacter (ds.reverse.map complexCharacterDataInv))
    (complex_inverse_positions hr)

private theorem transpose_K (hr : ds.length = n) (k : U) (v : Standard n ds) :
    complexStandardRep n (ds.reverse.map complexCharacterDataInv) k (transposeEquiv hr v) =
      transposeEquiv hr (complexStandardRep n ds ((complexTranspose n).onK k) v) := by
  rw [complexTranspose_onK]
  exact (@ComplexTransposeStandardDuality.twistEquiv_rep n (complexPositionCharacter ds)
    (complexPositionCharacter (ds.reverse.map complexCharacterDataInv))
    (complex_inverse_positions hr) k v).symm

private theorem transpose_X (hr : ds.length = n) (X : M) (v : Standard n ds) :
    complexStandardLie n (ds.reverse.map complexCharacterDataInv) ((1 : ℂ) ⊗ₜ[ℝ] X)
        (transposeEquiv hr v) =
      transposeEquiv hr (complexStandardLie n ds
        ((1 : ℂ) ⊗ₜ[ℝ] (mfderiv I I (complexTranspose n).α 1 X)) v) +
        Archimedean.rightDerivative I X (complexTranspose n).χ 1 • transposeEquiv hr v := by
  have hc : Archimedean.rightDerivative I X (complexTranspose n).χ 1 = 0 :=
    rightDerivative_trivial X
  rw [complexTranspose_differential, hc, zero_smul, add_zero]
  exact (@ComplexTransposeStandardDuality.twistEquiv_lie_one_tmul n (complexPositionCharacter ds)
    (complexPositionCharacter (ds.reverse.map complexCharacterDataInv))
    (complex_inverse_positions hr) X v).symm

set_option backward.isDefEq.respectTransparency true in
/-- Pullback by inverse transpose gives the reverse list of inverse characters. -/
theorem IsComplexHilbertParameter.transpose
    {π : HilbertRepresentation.{0,w} (GeneralLinear n ℂ)} (h : IsComplexHilbertParameter π ds)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) :
    IsComplexHilbertParameter ((complexTranspose n).change π)
      (ds.reverse.map complexCharacterDataInv) := by
  have hr : ds.length = n := h.choose_spec.2.2.1
  have ho := complex_inverse_order (ds := ds) h.choose_spec.2.2.2.1
  have hl : (ds.reverse.map complexCharacterDataInv).length = n := by
    rw [List.length_map, List.length_reverse, hr]
  have hK := transpose_K hr
  have hX := transpose_X hr
  with_reducible
    exact @IsComplexHilbertParameter.change n π ds (ds.reverse.map complexCharacterDataInv)
      h hu hi (complexTranspose n) hl ho (transposeEquiv hr) hK hX

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
