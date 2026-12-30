import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLChangeTempered
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealWeilDual
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLCharacterChanges
import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointSemisimple

/-! # Signed GL substitutions followed by imaginary twists -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.Weil.Archimedean Langlands.Endoscopy.Parameter Langlands.LocalFactor.Archimedean
  Langlands.RealReductive Langlands.Archimedean Langlands.Endoscopy.Real.TemperedParameter
  Langlands.Endoscopy.Real.TemperedParameter.UnitaryMonomial
open ClassicalForm ComplexClassical
open scoped _root_.Matrix _root_.Matrix.Norms.Operator Manifold ContDiff

universe w
variable {n : ℕ}

section Changes

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] (D E : BlockChange F n)

/-- First change the representation by `D`, then by `E`. -/
def BlockChange.followedBy : BlockChange F n where
  α := D.α.comp E.α
  surj := D.surj.comp E.surj
  smooth := D.smooth.comp E.smooth
  compact := fun h => D.compact (E.compact h)
  χ := E.χ * D.χ.comp E.α
  smoothχ := contDiff_mul.contMDiff.comp (E.smoothχ.prodMk_space (D.smoothχ.comp E.smooth))
  norm g := by rw [MonoidHom.mul_apply, norm_mul, E.norm, MonoidHom.comp_apply, D.norm, mul_one]
  trivial := fun h => by
    rw [MonoidHom.mul_apply, E.trivial h, MonoidHom.comp_apply, D.trivial (E.compact h), one_mul]

theorem BlockChange.followedBy_change (π : HilbertRepresentation.{0,w} (GeneralLinear n F)) :
    (D.followedBy E).change π = E.change (D.change π) := by
  have he : ((D.followedBy E).change π).action = (E.change (D.change π)).action := by
    ext g v
    exact (smul_smul (E.χ g) (D.χ (E.α g)) (π.action (D.α (E.α g)) v)).symm
  dsimp only [BlockChange.change] at he ⊢
  congr 1

end Changes

section Real

variable {π : HilbertRepresentation.{0,w} (GL (Fin n) ℝ)}
  {φ : LRep .archimedean RealWeil n}

/-- A bounded real list defines an admissible representation in any basis. -/
theorem isL_realWeilMatrix {ds : List RealBlock} (hd : IsBoundedReal ds)
    (e : (realModel ds).val.obj ≃ₗ[ℂ] (Fin n → ℂ)) :
    IsL (k := .archimedean) (W := RealWeil) (realWeilMatrix ds e) := by
  have hr : realRank ds = n := by
    rw [← realModel_rank]
    exact e.finrank_eq.trans (Module.finrank_fin_fun ℂ)
  obtain ⟨f, χ, _, hf⟩ := exists_realWeilMatrix_diagonal hd hr
  obtain ⟨g, hg⟩ := realWeilMatrix_conjugate f e
  refine ⟨?_, continuous_of_complex (realWeilMatrix ds e) ?_, ?_⟩
  · intro w
    exact ClassicalAdjoint.isSemisimple_of_zpow_mem (realWeilMatrix ds e w)
      (boundedOnWeil_realWeilMatrix hd e)
      (fun j => subset_closure ⟨w ^ j, map_zpow _ _ _⟩)
  · simp only [hg, hf]
    exact (continuous_const.mul (continuous_diagGL _ fun i => (χ i).continuous)).mul continuous_const
  · intro i j
    exact ⟨MvPolynomial.C ((realWeilMatrix ds e 1).val i j), fun d => by
      rw [MvPolynomial.eval_C]; rfl⟩

theorem IsRealMatrixParameter.exactTwist (h : IsRealMatrixParameter π φ)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) (s : ℂ) (hs : s.re = 0) :
    ∃ ψ, IsRealMatrixParameter ((realTwist n s hs).change π) ψ ∧
      ∀ g, (ψ.val g).val = realWeilPower s g • (φ.val g).val := by
  obtain ⟨ds, e, hd, hb, he⟩ := h
  obtain ⟨f, hf⟩ := realWeilMatrix_twist s e
  have hz := hb.twist s hs
  exact ⟨⟨_, isL_realWeilMatrix hz f⟩, ⟨_, f, hd.twist hu hi s hs, hz, rfl⟩,
    fun g => by rw [he]; exact hf g⟩

theorem IsRealMatrixParameter.exactTranspose (h : IsRealMatrixParameter π φ)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) :
    ∃ ψ, IsRealMatrixParameter ((realTranspose n).change π) ψ ∧
      ∀ g, (ψ.val g).val = ((φ.val g)⁻¹).valᵀ := by
  obtain ⟨ds, e, hd, hb, he⟩ := h
  obtain ⟨f, hf⟩ := realWeilMatrix_duality e
  have hz := hb.positiveDual
  exact ⟨⟨_, isL_realWeilMatrix hz f⟩, ⟨_, f, hd.transpose hu hi hb, hz, rfl⟩,
    fun g => by rw [he]; exact hf g⟩

/-- Optional inverse transpose, then the imaginary power of the absolute determinant. -/
def realSigned (n : ℕ) (dual : Bool) (t : ℝ) : BlockChange ℝ n :=
  let D := realTwist n (t * Complex.I) (by simp)
  if dual then (realTranspose n).followedBy D else D

theorem IsRealMatrixParameter.signed (h : IsRealMatrixParameter π φ)
    (ht : IsIrreducibleUnitaryTempered (glReal n) π) (dual : Bool) (t : ℝ) :
    IsIrreducibleUnitaryTempered (glReal n) ((realSigned n dual t).change π) ∧
    ∃ ψ, IsRealMatrixParameter ((realSigned n dual t).change π) ψ ∧
      ∀ g, (ψ.val g).val = realWeilPower (t * Complex.I) g •
        (if dual then ((φ.val g)⁻¹).valᵀ else (φ.val g).val) := by
  cases dual
  · exact ⟨realTwist_tempered ht (t * Complex.I) (by simp),
      h.exactTwist ht.1 ht.2.1 (t * Complex.I) (by simp)⟩
  · simp only [realSigned, ↓reduceIte, BlockChange.followedBy_change]
    have hu := realTranspose_tempered ht
    obtain ⟨ψ, hψ, he⟩ := h.exactTranspose ht.1 ht.2.1
    obtain ⟨ρ, hρ, hf⟩ := hψ.exactTwist hu.1 hu.2.1 (t * Complex.I) (by simp)
    exact ⟨realTwist_tempered hu (t * Complex.I) (by simp), ρ, hρ, fun g => by rw [hf, he]⟩

end Real

section Complex

variable {π : HilbertRepresentation.{0,w} (GL (Fin n) ℂ)} {χ : TorusCharacter n}

/-- Optional field conjugation and inverse transpose, then a normalized twist. -/
def complexSigned (n : ℕ) (conj dual : Bool) (t : ℝ) : BlockChange ℂ n :=
  let D := complexTwist n (t * Complex.I) (by simp)
  let E := if dual then (complexTranspose n).followedBy D else D
  if conj then (fieldConjugation n).followedBy E else E

def signedCharacters (χ : TorusCharacter n) (conj dual : Bool) (t : ℝ) : TorusCharacter n :=
  let χ' := if conj then conjugateCharacters χ else χ
  shiftCharacters (if dual then inverseCharacters χ' else χ') t

private theorem complexSigned_noConj (h : IsGLCharacterParameter π χ)
    (ht : IsIrreducibleUnitaryTempered (glComplex n) π) (dual : Bool) (t : ℝ) :
    IsIrreducibleUnitaryTempered (glComplex n) ((complexSigned n false dual t).change π) ∧
    IsGLCharacterParameter ((complexSigned n false dual t).change π)
      (signedCharacters χ false dual t) := by
  cases dual
  · exact ⟨complexTwist_tempered ht (t * Complex.I) (by simp), h.shift ht.1 ht.2.1 t⟩
  · simp only [complexSigned, signedCharacters, Bool.false_eq_true, ↓reduceIte,
      BlockChange.followedBy_change]
    have hu := complexTranspose_tempered ht
    exact ⟨complexTwist_tempered hu (t * Complex.I) (by simp),
      (h.transpose ht.1 ht.2.1).shift hu.1 hu.2.1 t⟩

theorem complexSigned_parameter (h : IsGLCharacterParameter π χ)
    (ht : IsIrreducibleUnitaryTempered (glComplex n) π) (conj dual : Bool) (t : ℝ) :
    IsIrreducibleUnitaryTempered (glComplex n) ((complexSigned n conj dual t).change π) ∧
    IsGLCharacterParameter ((complexSigned n conj dual t).change π)
      (signedCharacters χ conj dual t) := by
  cases conj
  · exact complexSigned_noConj h ht dual t
  · change IsIrreducibleUnitaryTempered _
      (((fieldConjugation n).followedBy (complexSigned n false dual t)).change π) ∧
      IsGLCharacterParameter
        (((fieldConjugation n).followedBy (complexSigned n false dual t)).change π) _
    rw [BlockChange.followedBy_change]
    exact complexSigned_noConj (h.conjugate ht.1 ht.2.1) (fieldConjugation_tempered ht) dual t

theorem glParameter_signedCharacters (χ : TorusCharacter n) (conj dual : Bool) (t : ℝ) :
    ∃ a : GL (Fin n) ℂ, ∀ z,
      (glParameter (signedCharacters χ conj dual t) z).val =
        ((((complexNorm z : ℝˣ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) •
          (a * (if dual then (glParameter χ (if conj then star z else z))⁻¹
                else glParameter χ (if conj then star z else z)) * a⁻¹).val := by
  let ψ := if conj then conjugateCharacters χ else χ
  have he (z : ComplexWeil) : glParameter ψ z = glParameter χ (if conj then star z else z) := by
    cases conj <;> rfl
  cases dual
  · refine ⟨1, fun z => ?_⟩
    change (glParameter (shiftCharacters ψ t) z).val = _
    rw [glParameter_shiftCharacters, he, one_mul, inv_one, mul_one]
    rfl
  · obtain ⟨a, ha⟩ := glParameter_inverseCharacters ψ
    refine ⟨a, fun z => ?_⟩
    change (glParameter (shiftCharacters (inverseCharacters ψ) t) z).val = _
    rw [glParameter_shiftCharacters, ha, he]
    rfl

end Complex

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
