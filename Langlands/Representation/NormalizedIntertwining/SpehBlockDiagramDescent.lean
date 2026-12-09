import Langlands.Representation.NormalizedIntertwining.PresentationChangeOfEmbedding
import Langlands.Representation.NormalizedIntertwining.RefinementIntegralSquare
import Langlands.Representation.NormalizedIntertwining.SpehBlockDiagramSpecialization
import Langlands.Representation.NormalizedIntertwining.SpehBlockOperatorComparison
import Langlands.Representation.NormalizedIntertwining.SpehBlockStageMaps

/-! Descent from the square-integrable segment diagram to the coarse Speh operator. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV

variable {p m : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {n k : Fin m → ℕ} {σ : Equiv.Perm (Fin m)}
  {w' : Equiv.Perm (Fin (∑ i, (k i + 1)))}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  (δ : letI := F.canonicalTopologicalData.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "T" => F.canonicalTopologicalData
local notation "B" => segmentBlockShape n k
local notation "S" => uniformSegmentRefinement n k
local notation "C" => reversedSegmentShape n k w'
local notation "pos" => segmentPosition k
local notation "hsize" => reversedSegmentShape_size n k w'
local notation "hindex" => reversedSegmentShape_index n k w'
local notation "τ" => segmentBlockPermutation n k σ
local notation "fineBlocks" => reversedSegmentBlocks n k w' δ
local notation "fineParameter" => reversedSegmentParameter n k w'
local notation "sortedParameter" => fun t =>
  permutedParameter («B» := segmentShape n k) w'⁻¹ (segmentParameter k t)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 2400 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The square-integrable diagram yields holomorphy and nonvanishing for the
coarse Speh operator when the refinement of its source has the reversal image. -/
theorem normalizedHolomorphicAt_of_centeredSegmentDiagram
    (hImage : LanglandsQuotientImageStatement.{uF, uV})
    (hDiagram : SquareIntegrableSegmentDiagramStatement.{uF, uV})
    (J : Blocks.{uF, max uF uV} T B)
    (hJ : ∀ i, (centeredSegmentDatum n k F δ i).IsSpeh (J i))
    (s : Fin m → ℂ) (hs : ∀ i j : Fin m, i < j → -1 < (s i - s j).re)
    (hsorted : Antitone (fun j => (sortedParameter s j).re))
    (f : ∀ t, RefinementStageMaps T C B S pos hsize (π := J) (ξ := fineBlocks)
      (s := t) (t := fineParameter t))
    (hf : ∀ t i, Function.Injective (f t i))
    (L : BlockTensor T B J →ₗ[ℂ] BlockTensor T C fineBlocks)
    (hL : ∀ t z, refinementCoefficientMap T C B S pos hsize (f t) z = L z)
    (hRange :
      let S₁ := permutedShape (segmentShape n k) w'⁻¹
      let S₂ := permutedShape S₁ w'
      let ρ := permutedBlocks («T» := T) («B» := S₁) w'
        (permutedBlocks («T» := T) («B» := segmentShape n k) w'⁻¹ (segmentBlocks T k δ))
      let u := fun t => permutedParameter («B» := S₁) w' (sortedParameter t)
      let H₂ := IsRestrictedPresentation
        (IsNormalizedPresentation F ψ ν («B» := S₂) (segmentReversal k) ρ) u
      ∀ A₂, IsValueAt H₂ s A₂ →
        (orderedRefinementInducedMap T C B S pos hsize hindex (f s)).range = A₂.range) :
    IsNormalizedHolomorphicAt F ψ ν σ J s ∧
      ∀ A, IsNormalizedValue F ψ ν σ J s A → A ≠ 0 := by
  let := (T).topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have hfirst (i j : Fin (∑ a, (k a + 1))) (hij : i < j) :
      -1 < (sortedParameter s i - sortedParameter s j).re := by
    rw [Complex.sub_re]
    linarith [hsorted hij.le]
  obtain ⟨E, hE⟩ :=
    hDiagram p F ψ ν m n k δ (fun i => (hJ i).1) J
      (centeredSegmentDatum_exists_normalizedImage ψ ν δ hImage hJ) τ w' s hfirst
      (fun i _ _ h => segmentBlockPermutation_strictMono n k σ i h) hs
  obtain ⟨Ec, hEc⟩ := hE.1
  have hEinj := hE.2.1
  have hEimage := hE.2.2.1
  have hvalues := hE.2.2.2.2
  obtain ⟨P₂, hP₂, hP₂reg⟩ := hvalues.2.1
  obtain ⟨P₃, hP₃, hP₃reg⟩ := hvalues.2.2.1
  obtain ⟨Q, hQ, hQreg⟩ := hvalues.2.2.2.2.2.1
  obtain ⟨P₆, hP₆, hPQ⟩ := hQ
  have hnonzero := hvalues.2.2.2.2.2.2
  have hQne : Q.value s ≠ 0 :=
    (hnonzero (P₃.value s) (Q.value s) ⟨P₃, hP₃, hP₃reg, rfl⟩
      ⟨Q, ⟨P₆, hP₆, hPQ⟩, hQreg, rfl⟩).2.2
  let G := fun t => orderedRefinementInducedMap T C B S pos hsize hindex (f t)
  let Gc : CompactChart T B J →ₗ[ℂ] CompactChart T C fineBlocks :=
    L.compLeft (maximalCompact T (∑ i, (k i + 1) * (n i + 1)))
  have hperm := reversedSegmentShape_blockPermutation n k w' σ
  have hSquare := orderedRefinementInducedIntegralSquare
    T C B S pos hsize hindex σ τ hperm f hf L hL ν.val
  have hD := hSquare.2.1
  have hGc := hSquare.2.2.1
  have hDc := hSquare.2.2.2.1
  have hEq : (G s).range = (E s).range :=
    (hRange (P₂.value s) ⟨P₂, hP₂, hP₂reg, rfl⟩).trans
      (hEimage s (P₂.value s) ⟨P₂, hP₂, hP₂reg, rfl⟩).symm
  obtain ⟨R, hPR, hRreg, hRne⟩ :=
    P₆.exists_restriction_changeOfEmbedding E G Ec Gc hEc hGc Q hEinj hEq hPQ hQreg hQne
  have hOperator := normalizedHolomorphicAt_of_centeredSegmentIntegralSquare (σ := σ) (w' := w')
    δ hImage J hJ G _ _ hD hDc hSquare.2.2.2.2
  exact hOperator P₆ hP₆ R hPR (s := s) hRreg hRne

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The local reversal inclusions realize the source image of the diagram
if their tensor of evaluations computes a map with the reversal range. -/
theorem normalizedHolomorphicAt_of_centeredSegmentReversalImage
    (hImage : LanglandsQuotientImageStatement.{uF, uV})
    (hDiagram : SquareIntegrableSegmentDiagramStatement.{uF, uV})
    (J : Blocks.{uF, max uF uV} T B)
    (hJ : ∀ i, (centeredSegmentDatum n k F δ i).IsSpeh (J i))
    (s : Fin m → ℂ) (hs : ∀ i j : Fin m, i < j → -1 < (s i - s j).re)
    (hsorted : Antitone (fun j => (sortedParameter s j).re))
    (b : ∀ i, CenteredSegmentInclusion n k δ J i)
    (hb : ∀ i, Function.Injective (b i))
    (R : InducedMap T B J s fineBlocks (fineParameter s))
    (hRcoeff : ∀ v g, reversedSegmentTensorRegroup n k w' δ (inducedEval (π := fineBlocks)
        (s := fineParameter s) (R v) g) =
      (PiTensorProduct.map (fun i => centeredSegmentInclusionEval n k δ i (b i)))
        (inducedEval (π := J) (s := s) v g))
    (hRrange :
      let S₁ := permutedShape (segmentShape n k) w'⁻¹
      let S₂ := permutedShape S₁ w'
      let ρ := permutedBlocks («T» := T) («B» := S₁) w'
        (permutedBlocks («T» := T) («B» := segmentShape n k) w'⁻¹ (segmentBlocks T k δ))
      let u := fun t => permutedParameter («B» := S₁) w' (sortedParameter t)
      let H₂ := IsRestrictedPresentation
        (IsNormalizedPresentation F ψ ν («B» := S₂) (segmentReversal k) ρ) u
      ∀ A₂, IsValueAt H₂ s A₂ → R.range = A₂.range) :
    IsNormalizedHolomorphicAt F ψ ν σ J s ∧
      ∀ A, IsNormalizedValue F ψ ν σ J s A → A ≠ 0 := by
  let F₀ := fixedReversedSegmentStageMapsOf n k w' δ b hb
  choose f hf hL using exists_reversedSegmentStageMaps n k w' δ F₀.1 F₀.2
  let L := fixedRefinementCoefficientMap T C B S pos hsize F₀.1
  have hEq := orderedRefinementInducedMap_eq_of_centeredSegmentEval
    n k w' δ b hb s (f s) (hL s) R hRcoeff
  refine normalizedHolomorphicAt_of_centeredSegmentDiagram (σ := σ) δ hImage hDiagram
    J hJ s hs hsorted f hf L hL ?_
  dsimp only
  intro A₂ hA₂
  rw [hEq]
  exact hRrange A₂ hA₂

end Langlands.NormalizedIntertwining
