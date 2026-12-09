import Langlands.Representation.NormalizedIntertwining.SpehBlockDiagramDescent

/-! Cancel the sorting permutation in the comparison with the segment reversal image. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV uW

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1800000 in
private theorem exists_reversalImage_of_shape_eq
    {p m N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {B C D : BlockShape N} (h : C = D)
    {J : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {ρ : Blocks.{uF, max uF uV} F.canonicalTopologicalData C}
    {ξ : Blocks.{uF, max uF uV} F.canonicalTopologicalData D} (hρ : HEq ρ ξ)
    {w : Equiv.Perm (Fin C.length)} {w' : Equiv.Perm (Fin D.length)} (hw : HEq w w')
    {u : (Fin m → ℂ) → Fin C.length → ℂ}
    {u' : (Fin m → ℂ) → Fin D.length → ℂ} (hu : HEq u u')
    (s : Fin m → ℂ) (s₀ : Fin B.length → ℂ) {W : Type uW} [AddCommMonoid W] [Module ℂ W]
    (L : BlockTensor F.canonicalTopologicalData (permutedShape C w) (permutedBlocks w ρ) ≃ₗ[ℂ] W)
    (L' : BlockTensor F.canonicalTopologicalData (permutedShape D w') (permutedBlocks w' ξ) ≃ₗ[ℂ] W)
    (hL : ∀ (v : ∀ i, permutedBlocks w ρ i) (v' : ∀ j, permutedBlocks w' ξ j),
      (∀ i j, i.val = j.val → HEq (v i) (v' j)) →
      L (PiTensorProduct.tprod ℂ v) = L' (PiTensorProduct.tprod ℂ v'))
    (z : induced F.canonicalTopologicalData B J s₀ → GeneralLinear N F.Carrier → W)
    (R : InducedMap F.canonicalTopologicalData B J s₀ (permutedBlocks w ρ)
      (permutedParameter w (u s)))
    (hRcoeff : ∀ v g, L (inducedEval (R v) g) = z v g)
    (hRrange : ∀ A,
      IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν w ρ) u) s A →
        R.range = A.range) :
    ∃ R' : InducedMap F.canonicalTopologicalData B J s₀ (permutedBlocks w' ξ)
        (permutedParameter w' (u' s)),
      (∀ v g, L' (inducedEval (R' v) g) = z v g) ∧
      ∀ A, IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν w' ξ) u') s A →
        R'.range = A.range := by
  subst D
  have hξ := eq_of_heq hρ
  have hw' := eq_of_heq hw
  have hu' := eq_of_heq hu
  subst ξ w' u'
  have hLL : L.toLinearMap = L'.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    apply hL v v
    intro i j hij
    have h := Fin.ext hij
    subst j
    rfl
  refine ⟨R, fun v g => ?_, hRrange⟩
  exact (DFunLike.congr_fun hLL (inducedEval (R v) g)).symm.trans (hRcoeff v g)

variable {p m : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {n k : Fin m → ℕ} {σ : Equiv.Perm (Fin m)}
  {w' : Equiv.Perm (Fin (∑ i, (k i + 1)))}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  (δ : letI := F.canonicalTopologicalData.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "T" => F.canonicalTopologicalData
local notation "B" => segmentBlockShape n k
local notation "S₀" => segmentShape n k
local notation "S₁" => permutedShape S₀ w'⁻¹
local notation "S₂" => permutedShape S₁ w'
local notation "ρ" => segmentBlocks T k δ
local notation "ρ₂" => permutedBlocks («T» := T) («B» := S₁) w'
  (permutedBlocks («T» := T) («B» := S₀) w'⁻¹ ρ)
local notation "r" => segmentReversal k
local notation "reverseBlocks" => permutedBlocks («T» := T) («B» := S₀) r ρ
local notation "reverseParameter" => fun t =>
  permutedParameter («B» := S₀) r (segmentParameter k t)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 3000000 in
/-- The reversal image in the original fine coordinates has the same
comparison with the coarse Speh embedding after cancellation of the sorting
permutation. -/
theorem normalizedHolomorphicAt_of_unsortedSegmentReversalImage
    (hImage : LanglandsQuotientImageStatement.{uF, uV})
    (hDiagram : SquareIntegrableSegmentDiagramStatement.{uF, uV})
    (J : Blocks.{uF, max uF uV} T B)
    (hJ : ∀ i, (centeredSegmentDatum n k F δ i).IsSpeh (J i))
    (s : Fin m → ℂ) (hs : ∀ i j : Fin m, i < j → -1 < (s i - s j).re)
    (hsorted : Antitone (fun j => (permutedParameter («B» := S₀) w'⁻¹ (segmentParameter k s) j).re))
    (b : ∀ i, CenteredSegmentInclusion n k δ J i)
    (hb : ∀ i, Function.Injective (b i))
    (L : BlockTensor T (permutedShape S₀ r) reverseBlocks ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun i => BlockTensor T (uniformSegmentRefinement n k i) (fun _ => δ i)))
    (c : (∀ j, reverseBlocks j) → ∀ (i : Fin m), Fin (k i + 1) → δ i)
    (hc : ∀ v i j, HEq (v (segmentPosition k ⟨i, j⟩)) (c v i j))
    (hL : ∀ v, L (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => PiTensorProduct.tprod ℂ (c v i)))
    (R : InducedMap T B J s reverseBlocks (reverseParameter s))
    (hRcoeff : ∀ v g, L (inducedEval (R v) g) =
      (PiTensorProduct.map (fun i => centeredSegmentInclusionEval n k δ i (b i)))
        (inducedEval (π := J) (s := s) v g))
    (hRrange : ∀ A,
      IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν («B» := S₀) r ρ)
        (segmentParameter k)) s A → R.range = A.range) :
    IsNormalizedHolomorphicAt F ψ ν σ J s ∧
      ∀ A, IsNormalizedValue F ψ ν σ J s A → A ≠ 0 := by
  let u := fun t => permutedParameter («B» := S₁) w'
    (permutedParameter («B» := S₀) w'⁻¹ (segmentParameter k t))
  have hu : HEq (segmentParameter k) u := heq_of_eq (funext fun t =>
    (permutedParameter_undoSort S₀ w' (segmentParameter k t)).symm)
  let L' := reversedSegmentTensorRegroup n k w' δ
  have hLL (v : ∀ i, reverseBlocks i) (v' : ∀ j, reversedSegmentBlocks n k w' δ j)
      (hv : ∀ i j, i.val = j.val → HEq (v i) (v' j)) :
      L (PiTensorProduct.tprod ℂ v) = L' (PiTensorProduct.tprod ℂ v') := by
    rw [hL]
    exact (reversedSegmentTensorRegroup_tprod n k w' δ v' (c v) (fun i j =>
      (hv _ _ rfl).symm.trans (hc v i j))).symm
  let z (v : induced T B J s) (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F.Carrier) :=
    (PiTensorProduct.map (fun i => centeredSegmentInclusionEval n k δ i (b i)))
      (inducedEval (π := J) (s := s) v g)
  obtain ⟨R', hR'coeff, hR'range⟩ :=
    exists_reversalImage_of_shape_eq (ν := ν) («B» := B) (C := S₀) (D := S₂) (J := J)
      («ρ» := ρ) (ξ := ρ₂) (w := r) («w'» := r) (u := segmentParameter k) (u' := u)
      (permutedShape_undoSort S₀ w').symm (permutedBlocks_undoSort_heq T S₀ w' ρ).symm
      HEq.rfl hu s s L L' hLL z R hRcoeff hRrange
  exact normalizedHolomorphicAt_of_centeredSegmentReversalImage (σ := σ) (w' := w') δ
    hImage hDiagram J hJ s hs hsorted b hb R' hR'coeff hR'range

end Langlands.NormalizedIntertwining
