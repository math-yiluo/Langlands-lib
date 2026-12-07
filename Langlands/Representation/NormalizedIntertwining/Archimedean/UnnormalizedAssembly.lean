import Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.GLOneCharacterBlock
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedDistributionQuotientProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningMajorantIntegrabilityProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviMajorantIntegrability
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesPresentation

/-!
# Presentations of `M(σ, π, ·)` from the principal series

For a field `F` (`ℝ` or `ℂ`) on which continuous characters of `Fˣ` are smooth of polynomial
growth, the distributional-quotient property of irreducible admissible blocks, its parabolic
induction, the integrability of majorants and the existence of presentations for the principal
series together give presentations of every unnormalized intertwining operator `M(σ, π, ·)`.
See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape GLOneBlock

/-- The existence of presentations of `M(σ, π, ·)` over `F` from the distributional-quotient
property, its parabolic induction, the integrability of majorants and the principal series
case. -/
theorem unnormalizedPresentationExistenceFor_of_inputs (F : Type) [RCLike F] [MeasurableSpace F]
    [BorelSpace F]
    (hsm : ∀ η : Fˣ → ℂ, Continuous η → η 1 = 1 → (∀ a b, η (a * b) = η a * η b) →
      IsSmoothCharacter η)
    (hIDQ : InducedDistributionQuotientFor F) (hD : PrincipalSeriesDistributionQuotientFor F)
    (hS1 : IntertwiningMajorantIntegrabilityFor F)
    (hS2 : PrincipalSeriesPresentationExistenceFor F) :
    UnnormalizedPresentationExistenceFor F := by
  classical
  intro μ N B π hπ σ
  let _ : ∀ n : ℕ, MeasurableSpace (unitaryCompact F n) := fun _ => borel _
  have _ : ∀ n : ℕ, BorelSpace (unitaryCompact F n) := fun _ => ⟨rfl⟩
  choose χ hχ r D c ν hν hskew hmaps hsurj using fun i => hD (B.size i) (π i) (hπ i)
  -- The singleton character blocks.
  let η : Fin N → Fˣ → ℂ := fun p => χ (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2
  have hη : ∀ p, IsSmoothCharacter (η p) := fun p =>
    hsm _ (hχ _ _).1 (hχ _ _).2.1 (hχ _ _).2.2
  let πt : Blocks F (singletons N) := fun p => characterBlock (hη p)
  let χt : ∀ p : Fin (singletons N).length,
      Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ := fun p =>
    (toContinuousCharacter (η p) (hχ _ _).1 (hχ _ _).2.1 (hχ _ _).2.2).toMonoidHom.comp
      Matrix.GeneralLinearGroup.det
  have hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1 :=
    fun p v g => characterBlock_apply (hη p) v g
  have hχtmem : ∀ p, (fun x => (χt p x : ℂ)) ∈ (πt p).space :=
    fun p => Submodule.mem_span_singleton_self _
  let χt' : ∀ p : Fin (singletons N).length,
      Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ :=
    fun p => χt ((singletonPermutation B σ)⁻¹ p)
  have hχt' : ∀ p (v : ((permutedBlocks (singletonPermutation B σ) πt :
      Blocks F (singletons N)) p).KFinite) g, v.val g = (χt' p g : ℂ) * v.val 1 :=
    fun p => hχt ((singletonPermutation B σ)⁻¹ p)
  have hχt'mem : ∀ p, (fun x => (χt' p x : ℂ)) ∈
      ((permutedBlocks (singletonPermutation B σ) πt : Blocks F (singletons N)) p).space :=
    fun p => hχtmem ((singletonPermutation B σ)⁻¹ p)
  -- The Levi quotients for `B` and for `σB`.
  have hspan : ∀ p : Fin N, (πt p).space = Submodule.span ℂ
      {fun g : Langlands.GeneralLinear 1 F =>
        χ (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2 (Matrix.GeneralLinearGroup.det g)} :=
    fun p => rfl
  have hIB := hIDQ N B π χ r D c ν πt hχ hν hskew hmaps hsurj hspan
  have hQ : IsLeviQuotient B π πt D c ν :=
    ⟨hν, hskew, fun s f hf => ((hIB s).1 f hf).1, fun s f hf X => ((hIB s).1 f hf).2 X,
      fun s f hf => (hIB s).2 f hf⟩
  have hspan' : ∀ p : Fin N,
      ((permutedBlocks (singletonPermutation B σ) πt : Blocks F (singletons N)) p).space =
        Submodule.span ℂ {(fun g : Langlands.GeneralLinear 1 F =>
          χ (σ⁻¹ ((permutedShape B σ).indexEquiv.symm p).1)
            ((permutedShape B σ).indexEquiv.symm p).2 (Matrix.GeneralLinearGroup.det g))} := by
    intro p
    change Submodule.span ℂ {(fun g : Langlands.GeneralLinear 1 F =>
      χ (B.indexEquiv.symm ((B.blockPermutation σ⁻¹)⁻¹ p)).1
        (B.indexEquiv.symm ((B.blockPermutation σ⁻¹)⁻¹ p)).2
        (Matrix.GeneralLinearGroup.det g))} = _
    have h1 : (B.indexEquiv.symm ((B.blockPermutation σ⁻¹)⁻¹ p)).1 =
        σ⁻¹ ((permutedShape B σ).indexEquiv.symm p).1 :=
      coordinateBlock_blockPermutation_inv B σ p
    rw [position_blockPermutation_inv B σ p, h1]
  have hIB' := hIDQ N (permutedShape B σ) (permutedBlocks σ π) (fun i => χ (σ⁻¹ i))
    (fun i => r (σ⁻¹ i)) (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) (fun i => ν (σ⁻¹ i))
    (permutedBlocks (singletonPermutation B σ) πt : Blocks F (singletons N))
    (fun i => hχ (σ⁻¹ i)) (fun i => hν (σ⁻¹ i)) (fun i => hskew (σ⁻¹ i))
    (fun i => hmaps (σ⁻¹ i)) (fun i => hsurj (σ⁻¹ i)) hspan'
  have hQ' : IsLeviQuotient (permutedShape B σ) (permutedBlocks σ π)
      (permutedBlocks (singletonPermutation B σ) πt : Blocks F (singletons N))
      (r := fun i => r (σ⁻¹ i)) (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i))
      (fun i => ν (σ⁻¹ i)) :=
    ⟨fun i => hν (σ⁻¹ i), fun i => hskew (σ⁻¹ i), fun s f hf => ((hIB' s).1 f hf).1,
      fun s f hf X => ((hIB' s).1 f hf).2 X, fun s f hf => (hIB' s).2 f hf⟩
  -- The majorant integrability for the singleton characters.
  have hdet : ∀ x : Fˣ, Matrix.GeneralLinearGroup.det (GeneralLinear.scalar (n := 1) x) = x :=
    fun x => Units.ext (by simp [GeneralLinear.scalar])
  choose Cη αη hgr using fun p => (hη p).growth
  have hχK : ∀ l, ∀ φ ∈ (πt l).KFinite, ∃ a : ℂ, φ = a • fun g :
      Langlands.GeneralLinear ((singletons N).size l) F => η l (Matrix.GeneralLinearGroup.det g) := by
    intro l φ hφ
    have h : φ ∈ Submodule.span ℂ {detChar (η l)} := by
      rw [← kFinite_characterBlock (hη l)]
      exact hφ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨a, rfl⟩
  have hgrowth : ∀ (a : Fin N → Fˣ) l,
      ‖(fun g : Langlands.GeneralLinear ((singletons N).size l) F =>
          η l (Matrix.GeneralLinearGroup.det g)) (singletonLevi F a l)‖ ≤
        (∑ l', |Cη l'|) * ‖(a l : F)‖ ^ αη l := by
    intro a l
    change ‖η l (Matrix.GeneralLinearGroup.det (GeneralLinear.scalar (n := 1) (a l)))‖ ≤ _
    rw [hdet]
    refine (hgr l (a l)).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun l' => |Cη l'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
  have hmaj := fun L => exists_integrable_leviSupMajorant hS1 μ B σ (π := πt)
    (fun l g => η l (Matrix.GeneralLinearGroup.det g)) (fun l => detChar_one (hη l)) hχK
    hgrowth L
  -- A presentation for the principal series and its transfer.
  obtain ⟨P, hP⟩ := hS2 μ N (singletons N) (fun _ => rfl) πt
    (fun p => isIrreducibleAdmissible_characterBlock (hη p)) (singletonPermutation B σ)
  obtain ⟨P', hP', -⟩ := exists_unnormalizedPresentation_of_leviQuotient μ B σ hQ hQ' χt hχt
    hχtmem χt' hχt' hχt'mem P hP hmaj
  exact ⟨P', hP'⟩

/-- The existence of presentations of `M(σ, π, ·)` over `ℝ` and over `ℂ` from the
distributional-quotient property of irreducible admissible blocks. -/
theorem unnormalizedPresentationExistence_of_principalSeriesDistributionQuotient
    (hD : PrincipalSeriesDistributionQuotient) : UnnormalizedPresentationExistence :=
  ⟨unnormalizedPresentationExistenceFor_of_inputs ℝ isSmoothCharacter_real
      inducedDistributionQuotient.1 hD.1 intertwiningMajorantIntegrability.1
      principalSeriesPresentationExistence_real,
    unnormalizedPresentationExistenceFor_of_inputs ℂ isSmoothCharacter_complex
      inducedDistributionQuotient.2 hD.2 intertwiningMajorantIntegrability.2
      principalSeriesPresentationExistence_complex⟩

end Langlands.NormalizedIntertwining.Archimedean
