import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonIntegralConvergence

/-!
# Refined integral for a real discrete block swap

The character lists of the real discrete blocks yield singleton blocks whose
swap presentation has the crossing denominator at the repeated parameters.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis
open Langlands.LocalFactor.Archimedean
open BlockShape Geometric

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {B : BlockShape n}
variable (cs : Fin B.length → List RealCharacterData)
variable (hlen : ∀ k, (cs k).length = B.size k)

/-- The character at a coordinate inside a block. -/
def realRefinementCharacter (k : Fin B.length) (a : Fin (B.size k)) :
    RealCharacterData :=
  (cs k).get (Fin.cast (hlen k).symm a)

theorem ofFn_realRefinementCharacter (k : Fin B.length) :
    List.ofFn (realRefinementCharacter cs hlen k) = cs k := by
  calc
    _ = List.ofFn (cs k).get := (List.ofFn_congr (hlen k) (cs k).get).symm
    _ = cs k := List.ofFn_get (cs k)

/-- The real character of a character datum is a smooth character of `ℝˣ`. -/
theorem isSmoothCharacter_realCharacterData (c : RealCharacterData) :
    GLOneBlock.IsSmoothCharacter (fun x => (c.character x : ℂ)) :=
  GLOneBlock.isSmoothCharacter_real _
    (Units.continuous_val.comp c.character.continuous)
    (by simp) (fun x y => by simp)

/-- Replace every block by the singleton blocks of its ordered characters. -/
def realCharacterRefinement : Blocks ℝ (singletons n) := fun p =>
  GLOneBlock.characterBlock (isSmoothCharacter_realCharacterData
    (realRefinementCharacter cs hlen (blockIndex B p) (B.indexEquiv.symm p).2))

theorem realCharacterRefinement_hasCharacter (p : Fin n) :
    HasRealSingletonCharacter (realCharacterRefinement cs hlen p)
      (realRefinementCharacter cs hlen (blockIndex B p) (B.indexEquiv.symm p).2) :=
  ⟨GLOneBlock.characterBlock_apply _, Submodule.mem_span_singleton_self _⟩

/-- The refined swap admits a presentation whose denominator at repeated
parameters depends only on the exponent supports of the two blocks. -/
theorem realDiscreteRefinedPresentation {d : Fin B.length → RealBlock}
    (hsupport : ∀ k, ((cs k).map RealCharacterData.exponent).Perm (realBlockSupport (d k)))
    {i j : Fin B.length} (hij : (j : ℕ) = (i : ℕ) + 1)
    (μ : AdditiveHaarMeasure ℝ) :
    let w : Equiv.Perm (Fin (singletons n).length) := coordinatePerm B (Equiv.swap i j)
    let ρ : Blocks ℝ (singletons n) := realCharacterRefinement cs hlen
    ∃ P : MeromorphicFamily (B := singletons n) (B' := permutedShape (singletons n) w)
        ρ (permutedBlocks (B := singletons n) w ρ) id
        (permutedParameter (B := singletons n) w),
      IsUnnormalizedPresentation (B := singletons n) μ w ρ P ∧
      ∀ s : Fin B.length → ℂ,
        P.den (fun p => s (blockIndex B p)) = realPairChartDenominator (d i) (d j) (s i - s j) := by
  have hs (k : Fin B.length) :
      (List.ofFn fun a => (realRefinementCharacter cs hlen k a).exponent).Perm
        (realBlockSupport (d k)) := by
    change (List.ofFn (RealCharacterData.exponent ∘ realRefinementCharacter cs hlen k)).Perm _
    rw [← List.map_ofFn, ofFn_realRefinementCharacter]
    exact hsupport k
  exact realSingletonPresentation_of_blockSwap B hij (realRefinementCharacter cs hlen)
    (hs i) (hs j) μ (realSingletonPresentationComposition μ n)
    (realCharacterRefinement cs hlen) (realCharacterRefinement_hasCharacter cs hlen)

end Langlands.NormalizedIntertwining.Archimedean
