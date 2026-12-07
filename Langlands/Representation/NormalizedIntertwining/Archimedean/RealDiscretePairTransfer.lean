import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteBlockQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedDistributionQuotientProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviMajorantIntegrability
import Langlands.Representation.NormalizedIntertwining.Archimedean.GLOneCharacterBlock
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexDiscretePairReduction

/-!
# Presentations for the swap of two real blocks with single parameter blocks

For irreducible admissible blocks of `GL_{n_k}(ℝ)` whose Langlands parameters are single real
blocks `d_k`, the swap of two adjacent blocks has an unnormalized presentation whose denominator
is the product of the crossing regularizers of the exponent supports of `d_i` and `d_j`. The
presentation is transferred from the singleton refinement by the ordered characters of the
blocks, given the integrability of intertwining majorants over `ℝ`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape GLOneBlock
open Langlands.LocalFactor.Archimedean Geometric

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Given the integrability of intertwining majorants over `ℝ`, the swap of two adjacent blocks
with single real parameter blocks `d_i`, `d_j` has an unnormalized presentation with denominator
`realPairChartDenominator (d i) (d j) (s i - s j)`. -/
theorem real_singleParameterSwap_presentation (hS1 : IntertwiningMajorantIntegrabilityFor ℝ)
    (μ : AdditiveHaarMeasure ℝ) {N : ℕ} (B : BlockShape N) (π : Blocks ℝ B)
    (d : Fin B.length → RealBlock)
    (hπ : ∀ k, (π k).IsIrreducibleAdmissible ∧ IsRealLanglandsParameter (π k) [d k])
    {i j : Fin B.length} (hij : (j : ℕ) = (i : ℕ) + 1) :
    ∃ P : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
        (permutedParameter (Equiv.swap i j)),
      IsUnnormalizedPresentation μ (Equiv.swap i j) π P ∧
      ∀ s, P.den s = realPairChartDenominator (d i) (d j) (s i - s j) := by
  classical
  let _ : ∀ n : ℕ, MeasurableSpace (unitaryCompact ℝ n) := fun _ => borel _
  have _ : ∀ n : ℕ, BorelSpace (unitaryCompact ℝ n) := fun _ => ⟨rfl⟩
  let σ : Equiv.Perm (Fin B.length) := Equiv.swap i j
  -- The ordered characters of the blocks and their principal series.
  let cs : Fin B.length → List RealCharacterData := fun k => realBlockCharacters (d k)
  have hlen : ∀ k, (cs k).length = B.size k := fun k => length_realBlockCharacters (hπ k).2.1
  let χ : Fin B.length → ℕ → ℝˣ → ℂ := fun k =>
    realPositionCharacter ((cs k).map RealBlock.character)
  have hχ : ∀ k a, Continuous (χ k a) ∧ χ k a 1 = 1 ∧
      ∀ x y, χ k a (x * y) = χ k a x * χ k a y :=
    fun k a => realPositionCharacter_map_character_isCharacter (cs k) a
  choose r D c ν hν hskew hmaps hsurj using
    fun k => real_singleParameter_distributionQuotient (hπ k).1 (hπ k).2
  -- The singleton character blocks.
  let πt : Blocks ℝ (singletons N) := realCharacterRefinement cs hlen
  let e : Fin N → RealCharacterData := fun p =>
    realRefinementCharacter cs hlen (blockIndex B p) (B.indexEquiv.symm p).2
  let η : Fin N → ℝˣ → ℂ := fun p x => ((e p).character x : ℂ)
  have hη : ∀ p, IsSmoothCharacter (η p) := fun p => isSmoothCharacter_realCharacterData (e p)
  let χt : ∀ p : Fin (singletons N).length,
      Langlands.GeneralLinear ((singletons N).size p) ℝ →* ℂˣ := fun p => realSingletonChar e p
  have hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1 :=
    fun p => (realCharacterRefinement_hasCharacter cs hlen p).1
  have hχtmem : ∀ p, (fun x => (χt p x : ℂ)) ∈ (πt p).space :=
    fun p => (realCharacterRefinement_hasCharacter cs hlen p).2
  let χt' : ∀ p : Fin (singletons N).length,
      Langlands.GeneralLinear ((singletons N).size p) ℝ →* ℂˣ :=
    fun p => χt ((singletonPermutation B σ)⁻¹ p)
  have hχt' : ∀ p (v : ((permutedBlocks (singletonPermutation B σ) πt :
      Blocks ℝ (singletons N)) p).KFinite) g, v.val g = (χt' p g : ℂ) * v.val 1 :=
    fun p => hχt ((singletonPermutation B σ)⁻¹ p)
  have hχt'mem : ∀ p, (fun x => (χt' p x : ℂ)) ∈
      ((permutedBlocks (singletonPermutation B σ) πt : Blocks ℝ (singletons N)) p).space :=
    fun p => hχtmem ((singletonPermutation B σ)⁻¹ p)
  -- The Levi quotients for `B` and for `σB`.
  have hIDQ : InducedDistributionQuotientFor ℝ :=
    inducedDistributionQuotientFor_of_kExtension kExtension_real
  have hspan : ∀ p : Fin N, (πt p).space = Submodule.span ℂ
      {fun g : Langlands.GeneralLinear 1 ℝ =>
        χ (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2 (Matrix.GeneralLinearGroup.det g)} :=
    realCharacterRefinement_space cs hlen
  have hIB := hIDQ N B π χ r D c ν πt hχ hν hskew hmaps hsurj hspan
  have hQ : IsLeviQuotient B π πt D c ν :=
    ⟨hν, hskew, fun s f hf => ((hIB s).1 f hf).1, fun s f hf X => ((hIB s).1 f hf).2 X,
      fun s f hf => (hIB s).2 f hf⟩
  have hspan' : ∀ p : Fin N,
      ((permutedBlocks (singletonPermutation B σ) πt : Blocks ℝ (singletons N)) p).space =
        Submodule.span ℂ {(fun g : Langlands.GeneralLinear 1 ℝ =>
          χ (σ⁻¹ ((permutedShape B σ).indexEquiv.symm p).1)
            ((permutedShape B σ).indexEquiv.symm p).2 (Matrix.GeneralLinearGroup.det g))} := by
    intro p
    rw [show ((permutedBlocks (singletonPermutation B σ) πt : Blocks ℝ (singletons N)) p).space =
      (πt ((B.blockPermutation σ⁻¹)⁻¹ p)).space from rfl, hspan]
    have h1 : (B.indexEquiv.symm ((B.blockPermutation σ⁻¹)⁻¹ p)).1 =
        σ⁻¹ ((permutedShape B σ).indexEquiv.symm p).1 :=
      coordinateBlock_blockPermutation_inv B σ p
    rw [position_blockPermutation_inv B σ p, h1]
  have hIB' := hIDQ N (permutedShape B σ) (permutedBlocks σ π) (fun i => χ (σ⁻¹ i))
    (fun i => r (σ⁻¹ i)) (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) (fun i => ν (σ⁻¹ i))
    (permutedBlocks (singletonPermutation B σ) πt : Blocks ℝ (singletons N))
    (fun i => hχ (σ⁻¹ i)) (fun i => hν (σ⁻¹ i)) (fun i => hskew (σ⁻¹ i))
    (fun i => hmaps (σ⁻¹ i)) (fun i => hsurj (σ⁻¹ i)) hspan'
  have hQ' : IsLeviQuotient (permutedShape B σ) (permutedBlocks σ π)
      (permutedBlocks (singletonPermutation B σ) πt : Blocks ℝ (singletons N))
      (r := fun i => r (σ⁻¹ i)) (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i))
      (fun i => ν (σ⁻¹ i)) :=
    ⟨fun i => hν (σ⁻¹ i), fun i => hskew (σ⁻¹ i), fun s f hf => ((hIB' s).1 f hf).1,
      fun s f hf X => ((hIB' s).1 f hf).2 X, fun s f hf => (hIB' s).2 f hf⟩
  -- The majorant integrability for the singleton characters.
  have hdet : ∀ x : ℝˣ, Matrix.GeneralLinearGroup.det (GeneralLinear.scalar (n := 1) x) = x :=
    fun x => Units.ext (by simp [GeneralLinear.scalar])
  choose Cη αη hgr using fun p => (hη p).growth
  have hχK : ∀ l, ∀ φ ∈ (πt l).KFinite, ∃ a : ℂ, φ = a • fun g :
      Langlands.GeneralLinear ((singletons N).size l) ℝ =>
        η l (Matrix.GeneralLinearGroup.det g) := by
    intro l φ hφ
    have h : φ ∈ Submodule.span ℂ {detChar (η l)} := by
      rw [← kFinite_characterBlock (hη l)]
      exact hφ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨a, rfl⟩
  have hgrowth : ∀ (a : Fin N → ℝˣ) l,
      ‖(fun g : Langlands.GeneralLinear ((singletons N).size l) ℝ =>
          η l (Matrix.GeneralLinearGroup.det g)) (singletonLevi ℝ a l)‖ ≤
        (∑ l', |Cη l'|) * ‖(a l : ℝ)‖ ^ αη l := by
    intro a l
    change ‖η l (Matrix.GeneralLinearGroup.det (GeneralLinear.scalar (n := 1) (a l)))‖ ≤ _
    rw [hdet]
    refine (hgr l (a l)).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun l' => |Cη l'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
  have hmaj := fun L => exists_integrable_leviSupMajorant hS1 μ B σ (π := πt)
    (fun l g => η l (Matrix.GeneralLinearGroup.det g)) (fun l => detChar_one (hη l)) hχK
    hgrowth L
  -- The refined presentation and its transfer.
  obtain ⟨P, hP, hPden⟩ := realDiscreteRefinedPresentation cs hlen (d := d)
    (fun k => realBlockCharacters_perm (d k)) hij μ
  obtain ⟨P', hP', hP'den⟩ := exists_unnormalizedPresentation_of_leviQuotient μ B σ hQ hQ' χt
    hχt hχtmem χt' hχt' hχt'mem P hP hmaj
  refine ⟨P', hP', fun s => ?_⟩
  rw [hP'den]
  exact hPden s

/-- Given the integrability of intertwining majorants over `ℝ`, the real case of the
archimedean discrete-pair holomorphy assertion holds. -/
theorem real_discretePairHolomorphy_of_majorant (hS1 : IntertwiningMajorantIntegrabilityFor ℝ) :
    DiscretePairHolomorphyFor ℝ realParameterSystem :=
  real_discretePair_of_characterSupportDenominator fun a _ B _ π d hπ _ _ hij =>
    real_singleParameterSwap_presentation hS1 (realParameterSystem.selfDualMeasure a) B π d
      (fun k => ⟨(hπ k).1, (hπ k).2.1⟩) hij

/-- Given the integrability of intertwining majorants over `ℝ`, the archimedean discrete-pair
holomorphy assertion holds over `ℝ` and over `ℂ`. -/
theorem discretePairHolomorphyStatement_of_majorant
    (hS1 : IntertwiningMajorantIntegrabilityFor ℝ) : DiscretePairHolomorphyStatement :=
  ⟨real_discretePairHolomorphy_of_majorant hS1, complex_discretePairHolomorphy⟩

end Langlands.NormalizedIntertwining.Archimedean
