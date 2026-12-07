import Langlands.Representation.NormalizedIntertwining.Archimedean.GLTwoDiscreteRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.RankOneBlockCharacter
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteRefinedPresentation

/-!
# Real blocks with a single parameter block as distributional quotients

An irreducible admissible block of `GL_n(ℝ)` whose Langlands parameter is a single real block
`d` is the image of the `K`-finite principal series of the ordered characters of `d` under a
distribution transform with finite measures and skew-symmetric letters. For a character block
the transform is the identity; for an induction block it is the transform of the module
`GLTwoDiscreteRealization`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open Langlands.LocalFactor.Archimedean
open BlockShape Geometric

/-! ## The ordered characters of a real block -/

/-- The ordered characters of a real block: `[c]` for a character block, and
`[cLow d, cHigh d]` for the induction block of `d`. -/
def realBlockCharacters : RealBlock → List RealCharacterData
  | .character c => [c]
  | .induced d => [RealTemperedForm.cLow d, RealTemperedForm.cHigh d]

theorem realBlockCharacters_perm (d : RealBlock) :
    ((realBlockCharacters d).map RealCharacterData.exponent).Perm (realBlockSupport d) := by
  cases d with
  | character c => exact List.Perm.refl _
  | induced c => exact List.Perm.swap _ _ _

theorem length_realBlockCharacters {n : ℕ} {d : RealBlock} (hr : realRank [d] = n) :
    (realBlockCharacters d).length = n := by
  cases d <;> simpa [realRank, realBlockCharacters, RealBlock.rank] using hr

/-- The positional characters of a list of character blocks are continuous characters. -/
theorem realPositionCharacter_map_character_isCharacter :
    ∀ (cs : List RealCharacterData) (i : ℕ),
      Continuous (realPositionCharacter (cs.map RealBlock.character) i) ∧
        realPositionCharacter (cs.map RealBlock.character) i 1 = 1 ∧
        ∀ a b, realPositionCharacter (cs.map RealBlock.character) i (a * b) =
          realPositionCharacter (cs.map RealBlock.character) i a *
            realPositionCharacter (cs.map RealBlock.character) i b
  | [], _ => ⟨continuous_const, rfl, fun _ _ => (mul_one 1).symm⟩
  | c :: _, 0 => by
    show Continuous (fun x : ℝˣ => (c.character x : ℂ)) ∧ (c.character 1 : ℂ) = 1 ∧
      ∀ a b : ℝˣ, (c.character (a * b) : ℂ) = c.character a * c.character b
    exact ⟨Units.continuous_val.comp (map_continuous c.character), by simp, fun a b => by simp⟩
  | _ :: cs, i + 1 => realPositionCharacter_map_character_isCharacter cs i

/-- At a position inside the list, the positional character is the character at that
position. -/
theorem realPositionCharacter_map_character_get :
    ∀ (cs : List RealCharacterData) (a : Fin cs.length),
      realPositionCharacter (cs.map RealBlock.character) a =
        fun x => ((cs.get a).character x : ℂ)
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: cs, ⟨a + 1, h⟩ =>
    realPositionCharacter_map_character_get cs ⟨a, Nat.lt_of_succ_lt_succ h⟩

/-! ## Character blocks of `GL_1(ℝ)` -/

/-- An irreducible admissible block of `GL_1(ℝ)` with parameter the character block of `c`
has the same `K`-finite functions as the principal series of `c`; the identity transform
(the empty word against the Dirac measure at `1`) realizes it. -/
theorem real_characterBlock_distributionQuotient {b : Block ℝ 1} {c : RealCharacterData}
    (hirr : b.IsIrreducibleAdmissible) (hp : IsRealLanglandsParameter b [.character c]) :
    letI : MeasurableSpace (unitaryCompact ℝ 1) := borel _
    ∃ (r : ℕ) (D : Fin r → List (Matrix (Fin 1) (Fin 1) ℝ)) (c' : Fin r → ℂ)
      (ν : Fin r → Measure (unitaryCompact ℝ 1)),
      (∀ j, IsFiniteMeasure (ν j)) ∧ (∀ j, ∀ X ∈ D j, X.conjTranspose = -X) ∧
      (∀ f ∈ kFiniteFunctions (principalSeries ℝ 1 (realPositionCharacter [.character c]))
          (unitaryCompact ℝ 1), distributionTransform ℝ D c' ν f ∈ b.KFinite) ∧
      ∀ f ∈ b.KFinite, ∃ f' ∈ kFiniteFunctions
          (principalSeries ℝ 1 (realPositionCharacter [.character c])) (unitaryCompact ℝ 1),
        distributionTransform ℝ D c' ν f' = f := by
  let _ : MeasurableSpace (unitaryCompact ℝ 1) := borel _
  have _ : BorelSpace (unitaryCompact ℝ 1) := ⟨rfl⟩
  set χv := RealRankOneStandardModule.characterVector c with hχv
  have hT : ∀ f : Langlands.GeneralLinear 1 ℝ → ℂ,
      distributionTransform ℝ (fun _ : Fin 1 => ([] : List (Matrix (Fin 1) (Fin 1) ℝ)))
        (fun _ => (1 : ℂ)) (fun _ => Measure.dirac 1) f = f := by
    intro f
    funext g
    simp [distributionTransform, iteratedRightDerivative, integral_dirac,
      Whittaker.rightTranslation]
  -- the character vector is a `K`-finite function of the principal series
  have hχPS : χv ∈ kFiniteFunctions
      (principalSeries ℝ 1 (realPositionCharacter [.character c])) (unitaryCompact ℝ 1) :=
    Submodule.mem_inf.mpr ⟨(RealRankOneStandardModule.characterVector_mem c).1.1,
      (RealRankOneStandardModule.characterVector_mem c).2⟩
  -- the character vector is a `K`-finite function of the block
  have hχb : χv ∈ b.KFinite := by
    obtain ⟨A, hA0, -⟩ := hp.2.2.2
    obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
      by_contra h
      exact hA0 (LinearMap.ext fun v => not_not.mp fun hv => h ⟨v, hv⟩)
    have heval := realRankOneBlock_eval hirr hp (A v)
    have h1 : (A v).val 1 ≠ 0 := by
      intro h0
      apply hv
      apply Subtype.ext
      funext g
      rw [heval g, h0, mul_zero]
      rfl
    have e : χv = ((A v).val 1)⁻¹ • (A v).val := by
      funext g
      rw [Pi.smul_apply, smul_eq_mul, heval g]
      field_simp
      rfl
    rw [e]
    exact b.KFinite.smul_mem _ (A v).2
  refine ⟨1, fun _ => [], fun _ => 1, fun _ => Measure.dirac 1, fun _ => inferInstance,
    fun _ X hX => by simp at hX, fun f hf => ?_, fun f hf => ⟨f, ?_, hT f⟩⟩
  · rw [hT f]
    have e : f = f 1 • χv := by
      funext g
      rw [Pi.smul_apply, smul_eq_mul,
        RealRankOneStandardModule.eval_formula c (Submodule.mem_inf.mp hf).1 g, mul_comm]
    rw [e]
    exact b.KFinite.smul_mem _ hχb
  · have e : f = f 1 • χv := by
      funext g
      rw [Pi.smul_apply, smul_eq_mul]
      exact (realRankOneBlock_eval hirr hp ⟨f, hf⟩ g).trans (mul_comm _ _)
    rw [e]
    exact Submodule.smul_mem _ _ hχPS

/-! ## Blocks with a single parameter block -/

/-- An irreducible admissible block of `GL_n(ℝ)` with Langlands parameter the single real
block `d` is the image of the `K`-finite principal series of the ordered characters of `d`
under a distribution transform with finite measures and skew-symmetric letters. -/
theorem real_singleParameter_distributionQuotient {n : ℕ} {b : Block ℝ n} {d : RealBlock}
    (hirr : b.IsIrreducibleAdmissible) (hp : IsRealLanglandsParameter b [d]) :
    letI : MeasurableSpace (unitaryCompact ℝ n) := borel _
    ∃ (r : ℕ) (D : Fin r → List (Matrix (Fin n) (Fin n) ℝ)) (c : Fin r → ℂ)
      (ν : Fin r → Measure (unitaryCompact ℝ n)),
      (∀ j, IsFiniteMeasure (ν j)) ∧ (∀ j, ∀ X ∈ D j, X.conjTranspose = -X) ∧
      (∀ f ∈ kFiniteFunctions (principalSeries ℝ n
          (realPositionCharacter ((realBlockCharacters d).map RealBlock.character)))
          (unitaryCompact ℝ n), distributionTransform ℝ D c ν f ∈ b.KFinite) ∧
      ∀ f ∈ b.KFinite, ∃ f' ∈ kFiniteFunctions (principalSeries ℝ n
          (realPositionCharacter ((realBlockCharacters d).map RealBlock.character)))
          (unitaryCompact ℝ n),
        distributionTransform ℝ D c ν f' = f := by
  have hn := length_realBlockCharacters hp.1
  cases d with
  | character c =>
    have h1 : n = 1 := hn.symm
    subst h1
    exact real_characterBlock_distributionQuotient hirr hp
  | induced c =>
    have h2 : n = 2 := hn.symm
    subst h2
    exact GLTwoDiscreteRealization.real_discreteBlock_distributionQuotient hirr hp

/-! ## The singleton refinement -/

variable {n : ℕ} {B : BlockShape n}
variable (cs : Fin B.length → List RealCharacterData)
variable (hlen : ∀ k, (cs k).length = B.size k)

/-- The singleton block of the refinement at a coordinate is spanned by the positional
character of its block at its position. -/
theorem realCharacterRefinement_space (p : Fin n) :
    (realCharacterRefinement cs hlen p).space = Submodule.span ℂ
      {fun g : Langlands.GeneralLinear 1 ℝ =>
        realPositionCharacter ((cs (B.indexEquiv.symm p).1).map RealBlock.character)
          (B.indexEquiv.symm p).2 (Matrix.GeneralLinearGroup.det g)} := by
  have h := realPositionCharacter_map_character_get (cs (B.indexEquiv.symm p).1)
    (Fin.cast (hlen _).symm (B.indexEquiv.symm p).2)
  change Submodule.span ℂ {GLOneBlock.detChar _} = _
  congr 2
  funext g
  change _ = realPositionCharacter ((cs (B.indexEquiv.symm p).1).map RealBlock.character)
    ((Fin.cast (hlen _).symm (B.indexEquiv.symm p).2 : Fin _) : ℕ)
    (Matrix.GeneralLinearGroup.det g)
  rw [h]
  rfl

end Langlands.NormalizedIntertwining.Archimedean
