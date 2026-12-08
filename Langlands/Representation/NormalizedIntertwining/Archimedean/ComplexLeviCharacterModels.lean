import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexStandardListCarrier
import Langlands.Representation.NormalizedIntertwining.Archimedean.GLOneCharacterBlock
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviNormalizedDescent
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviMajorantIntegrability
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningMajorantIntegrabilityProof

/-!
# The singleton character models for complex Levi quotients

The characters of the complex inducing principal series define actual one-dimensional
blocks on the singleton shape. These blocks have the expected rank-one parameters and
supply the integrable Levi majorants used in distributional descent.
-/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric Langlands.LocalFactor.Archimedean
open BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)

set_option backward.isDefEq.respectTransparency false

namespace GLOneBlock

variable (d : ComplexCharacterData)

theorem isSmoothCharacter_complexCharacterData : IsSmoothCharacter (fun z => d.character z) :=
  isSmoothCharacter_complex (fun z => d.character z)
    (Units.continuous_val.comp d.character.continuous) (by simp) (fun x y => by simp)

/-- The determinant character attached to one complex standard entry. -/
def complexCharacterBlock : Block ℂ 1 :=
  characterBlock (isSmoothCharacter_complexCharacterData d)

private theorem complexCharacterBlock_eq_standard :
    complexCharacterBlock d = complexStandardBlock 1 [d] Nat.one_pos rfl := by
  have hdiag (g : Langlands.GeneralLinear 1 ℂ) :
      Iwasawa.diagonalUnits (fun _ : Fin 1 => Matrix.GeneralLinearGroup.det g) = g := by
    apply Units.ext
    ext i j
    fin_cases i
    fin_cases j
    simp [Iwasawa.diagonalUnits_val]
  have hchar (a : Fin 1 → ℂˣ) : principalSeriesCharacter ℂ 1 (complexPositionCharacter [d]) a =
      (d.character (a 0) : ℂ) := by simp [principalSeriesCharacter, complexPositionCharacter]
  have hspace : (complexCharacterBlock d).space = (complexStandardBlock 1 [d] Nat.one_pos rfl).space := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro f hf
      obtain rfl : f = detChar (fun z => d.character z) := hf
      refine ⟨(complexCharacterBlock d).smooth _ (Submodule.subset_span rfl), fun a u g => ?_⟩
      have hu : (u : Langlands.GeneralLinear 1 ℂ) = 1 := by
        apply Units.ext
        ext i j
        fin_cases i
        fin_cases j
        exact u.2.2 0
      rw [hu, mul_one, hchar]
      simp [detChar, Iwasawa.det_diagonalUnits]
    · intro f hf
      apply Submodule.mem_span_singleton.mpr
      refine ⟨f 1, funext fun g => ?_⟩
      have he := hf.2 (fun _ : Fin 1 => Matrix.GeneralLinearGroup.det g) 1 1
      rw [OneMemClass.coe_one, mul_one, mul_one, hdiag, hchar] at he
      change f 1 * (d.character (Matrix.GeneralLinearGroup.det g) : ℂ) = f g
      rw [he, mul_comm]
  generalize hb : complexCharacterBlock d = b at hspace ⊢
  generalize hc : complexStandardBlock 1 [d] Nat.one_pos rfl = c at hspace ⊢
  cases b
  cases c
  cases hspace
  rfl

/-- The character block has its singleton Langlands parameter. -/
theorem isComplexLanglandsParameter_complexCharacterBlock :
    IsComplexLanglandsParameter (complexCharacterBlock d) [d] := by
  rw [complexCharacterBlock_eq_standard]
  exact isComplexLanglandsParameter_complexStandardBlock_singleton d

theorem isIrreducibleAdmissible_complexCharacterBlock : (complexCharacterBlock d).IsIrreducibleAdmissible :=
  isIrreducibleAdmissible_characterBlock _

end GLOneBlock

variable {N : ℕ} (B : BlockShape N) (d : ∀ i, Fin (B.size i) → ComplexCharacterData)

/-- The character data in the ambient Borel order. -/
def complexLeviCharacter (p : Fin N) : ComplexCharacterData :=
  d (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2

/-- The actual singleton blocks used as the source for a complex Levi quotient. -/
def complexLeviFineBlocks : Blocks ℂ (BlockShape.singletons N) :=
  fun p => GLOneBlock.complexCharacterBlock (complexLeviCharacter B d p)

/-- The determinant characters of the singleton blocks. -/
def complexLeviFineCharacter (p : Fin N) : Langlands.GeneralLinear 1 ℂ →* ℂˣ :=
  (complexLeviCharacter B d p).character.toMonoidHom.comp Matrix.GeneralLinearGroup.det

theorem complexLeviFineCharacter_mem (p : Fin N) :
    (fun g => (complexLeviFineCharacter B d p g : ℂ)) ∈ (complexLeviFineBlocks B d p).space :=
  Submodule.subset_span rfl

theorem complexLeviFineCharacter_apply (p : Fin N) (v : (complexLeviFineBlocks B d p).KFinite)
    (g : Langlands.GeneralLinear 1 ℂ) :
    v.val g = (complexLeviFineCharacter B d p g : ℂ) * v.val 1 :=
  GLOneBlock.characterBlock_apply
    (GLOneBlock.isSmoothCharacter_complexCharacterData (complexLeviCharacter B d p)) v g

/-- Moving coarse blocks permutes the corresponding Borel characters. -/
theorem complexLeviCharacter_perm (σ : Equiv.Perm (Fin B.length)) (p : Fin N) :
    complexLeviCharacter B d ((singletonPermutation B σ)⁻¹ p) =
      complexLeviCharacter (permutedShape B σ) (fun i => d (σ⁻¹ i)) p := by
  exact congrArg (fun q : B.Index => d q.1 q.2) (indexEquiv_symm_blockPermutation_inv B σ p)

/-- The right-cone integral majorants exist for these singleton character blocks. -/
theorem complexLeviFineBlocks_hasLeviQuotientMajorants (μ : AdditiveHaarMeasure ℂ)
    (σ : Equiv.Perm (Fin B.length)) : HasLeviQuotientMajorants μ B σ (complexLeviFineBlocks B d) := by
  let η (l : Fin N) (x : ℂˣ) : ℂ := (complexLeviCharacter B d l).character x
  have hη (l : Fin N) := GLOneBlock.isSmoothCharacter_complexCharacterData (complexLeviCharacter B d l)
  choose C α hC using fun l => (hη l).growth
  let C₀ := ∑ l, |C l|
  let ψ (l : Fin N) (g : Langlands.GeneralLinear 1 ℂ) : ℂ := complexLeviFineCharacter B d l g
  have hψ₁ (l : Fin N) : ψ l 1 = 1 := by simp [ψ]
  have hψ (l : Fin N) (f : Langlands.GeneralLinear 1 ℂ → ℂ) (hf : f ∈ (complexLeviFineBlocks B d l).KFinite) :
      ∃ c : ℂ, f = c • ψ l := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf.1
    exact ⟨c, hc.symm⟩
  have hg (a : Fin N → ℂˣ) (l : Fin N) : ‖ψ l (singletonLevi ℂ a l)‖ ≤ C₀ * ‖(a l : ℂ)‖ ^ α l := by
    have hdet : Matrix.GeneralLinearGroup.det (singletonLevi ℂ a l) = a l := by
      rw [singletonLevi_apply]
      apply Units.ext
      simp [GeneralLinear.scalar]
    change ‖η l (Matrix.GeneralLinearGroup.det (singletonLevi ℂ a l))‖ ≤ _
    rw [hdet]
    refine (hC l (a l)).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
    exact (le_abs_self _).trans (Finset.single_le_sum (fun p _ => abs_nonneg (C p)) (Finset.mem_univ l))
  intro L
  exact exists_integrable_leviSupMajorant intertwiningMajorantIntegrability.2 μ B σ
    (π := complexLeviFineBlocks B d) ψ hψ₁ hψ hg L

end Langlands.NormalizedIntertwining.Archimedean
