import Langlands.Representation.NormalizedIntertwining.RefinementStageShifts
import Langlands.Representation.NormalizedIntertwining.SpehBlockCenteredReduction
import Langlands.Representation.NormalizedIntertwining.SpehBlockCommonChamber
import Langlands.Representation.NormalizedIntertwining.SpehBlockStageCoordinates

/-! Inner induction maps for the reversed, centered Speh segments. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis Parabolic

universe uF uV

variable {p m : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (n k : Fin m → ℕ) (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
  (δ : letI := F.canonicalTopologicalData.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "Topo" => F.canonicalTopologicalData
local notation "BS" => segmentBlockShape n k
local notation "CS" => reversedSegmentShape n k w'
local notation "SR" => uniformSegmentRefinement n k
local notation "pos" => segmentPosition k
local notation "hsize" => reversedSegmentShape_size n k w'

/-- The factors after undoing the sorting and reversing within segments. -/
abbrev reversedSegmentBlocks : Blocks.{uF, max uF uV} Topo CS :=
  let S₀ := segmentShape n k
  let S₁ := permutedShape S₀ w'⁻¹
  let S₂ := permutedShape S₁ w'
  permutedBlocks («T» := Topo) (B := S₂) (segmentReversal k)
    (permutedBlocks («T» := Topo) (B := S₁) w'
      (permutedBlocks («T» := Topo) (B := S₀) w'⁻¹ (segmentBlocks Topo k δ)))

/-- The parameters in the reversed order of the segment factors. -/
abbrev reversedSegmentParameter (t : Fin m → ℂ) : Fin (CS).length → ℂ :=
  let S₀ := segmentShape n k
  let S₁ := permutedShape S₀ w'⁻¹
  let S₂ := permutedShape S₁ w'
  permutedParameter (B := S₂) (segmentReversal k)
    (permutedParameter (B := S₁) w'
      (permutedParameter (B := S₀) w'⁻¹ (segmentParameter k t)))

local notation "fineBlocks" => reversedSegmentBlocks n k w' δ
local notation "fineParameter" => reversedSegmentParameter n k w'

private abbrev centeredParameter (i : Fin m) (j : Fin (k i + 1)) : ℂ :=
  (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)

private theorem reversedSegmentParameter_apply (t : Fin m → ℂ)
    (i : Fin m) (c : Fin (k i + 1)) :
    fineParameter t (pos ⟨i, c⟩) = centeredParameter k i c.rev + t i :=
  segmentParameter_reversed_apply n k w' t i c

theorem reversedSegmentParameter_eq_add (t : Fin m → ℂ) :
    fineParameter t = fun j => fineParameter 0 j + t ((pos).symm j).1 := by
  funext j
  obtain ⟨⟨i, c⟩, rfl⟩ := (pos).surjective j
  simp only [reversedSegmentParameter_apply, Equiv.symm_apply_apply, Pi.zero_apply, add_zero]

set_option backward.isDefEq.respectTransparency.types false in
private theorem reversedSegmentFactor_eq (i : Fin m) (c : Fin (k i + 1)) :
    letI := (Topo).topology
    ((hsize ⟨i, c⟩).symm ▸ twistedBlocks Topo CS fineBlocks (fineParameter 0) (pos ⟨i, c⟩) :
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((SR i).size c) F.Carrier)) =
    twistedBlocks Topo (permutedShape (SR i) Fin.revPerm)
      (permutedBlocks (B := SR i) Fin.revPerm (fun _ => δ i))
      (permutedParameter (B := SR i) Fin.revPerm (centeredParameter k i)) c := by
  let := (Topo).topology
  let j := (pos).symm ((w'⁻¹)⁻¹ (w'⁻¹ ((segmentReversal k)⁻¹ (pos ⟨i, c⟩))))
  have hj : j = ⟨i, c.rev⟩ := by
    dsimp only [j]
    rw [inv_inv, segmentReversal_inv_segmentPosition]
    change (pos).symm (w' (w'.symm _)) = _
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have hu : fineParameter 0 (pos ⟨i, c⟩) = centeredParameter k i c.rev := by
    simpa only [Pi.zero_apply, add_zero] using reversedSegmentParameter_apply n k w' 0 i c
  have hcast (i₀ i₁ : Fin m) (hi : i₀ = i₁)
      (hr : n i₁ + 1 = n i₀ + 1) (z : ℂ) :
      (hr.symm ▸ SmoothRep.twist ((Topo).determinantComplexPower (n i₀ + 1) z)
        ((Topo).isOpen_ker_determinantComplexPower (n i₀ + 1) z) (δ i₀) :
        SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i₁ + 1) F.Carrier)) =
      SmoothRep.twist ((Topo).determinantComplexPower (n i₁ + 1) z)
        ((Topo).isOpen_ker_determinantComplexPower (n i₁ + 1) z) (δ i₁) := by
    subst i₁
    rfl
  let hr : n i + 1 = n j.1 + 1 := hsize ⟨i, c⟩
  change (hr.symm ▸ SmoothRep.twist
      ((Topo).determinantComplexPower (n j.1 + 1) (fineParameter 0 (pos ⟨i, c⟩)))
      ((Topo).isOpen_ker_determinantComplexPower (n j.1 + 1) (fineParameter 0 (pos ⟨i, c⟩))) (δ j.1) :
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier)) = _
  rw [hu]
  exact hcast j.1 i (congrArg Sigma.fst hj) hr _

set_option backward.isDefEq.respectTransparency.types false in
/-- The inner factors of a reversed segment are the original copies with
their centered parameters in increasing order. -/
theorem orderedRefinementTensorFactors_reversedSegment (i : Fin m) :
    letI := (Topo).topology
    orderedRefinementTensorFactors F Topo CS BS SR pos hsize
        (twistedBlocks Topo CS fineBlocks (fineParameter 0)) i =
      FiniteTensor.externalSmoothObject
        (twistedBlocks Topo (SR i) (fun _ => δ i) (fun c => centeredParameter k i c.rev)) := by
  let := (Topo).topology
  exact congrArg (fun A : Blocks.{uF, max uF uV} Topo (SR i) => FiniteTensor.externalSmoothObject A)
    (funext (reversedSegmentFactor_eq n k w' δ i))

private abbrev localBlockMap (J : Blocks.{uF, max uF uV} Topo BS) (i : Fin m)
    (M : letI := (Topo).topology
      SmoothRep.{0, uF, max uF uV} ℂ ((SR i).Levi F.Carrier)) :=
  letI := (Topo).topology
  (J i).representation.IntertwiningMap
    ((Topo).normalizedParabolicInduced (SR i) M.representation)

/-- A block map into the induction of the increasing centered segment. -/
abbrev CenteredSegmentInclusion (J : Blocks.{uF, max uF uV} Topo BS) (i : Fin m) :=
  letI := (Topo).topology
  localBlockMap n k J i (FiniteTensor.externalSmoothObject
    (twistedBlocks Topo (SR i) (fun _ => δ i) (fun c => centeredParameter k i c.rev)))

private def transportLocalBlockInclusion
    (J : Blocks.{uF, max uF uV} Topo BS) (i : Fin m)
    {X Y : letI := (Topo).topology
      SmoothRep.{0, uF, max uF uV} ℂ ((SR i).Levi F.Carrier)}
    (h : X = Y) (b : {b : localBlockMap n k J i Y // Function.Injective b}) :
    {b : localBlockMap n k J i X // Function.Injective b} :=
  Eq.mpr (congrArg (fun A => {b : localBlockMap n k J i A // Function.Injective b}) h) b

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Transport a chosen family of local inclusions to the ordered refinement. -/
def fixedReversedSegmentStageMapsOf
    {J : Blocks.{uF, max uF uV} Topo BS}
    (b : ∀ i, CenteredSegmentInclusion n k δ J i)
    (hb : ∀ i, Function.Injective (b i)) :
    {f : FixedRefinementStageMaps Topo CS BS SR pos hsize (J := J) (ξ := fineBlocks)
      (v := fineParameter 0) // ∀ i, Function.Injective (f i)} := by
  let c (i : Fin m) := transportLocalBlockInclusion n k J i
    (orderedRefinementTensorFactors_reversedSegment n k w' δ i) ⟨b i, hb i⟩
  exact ⟨fun i => (c i).1, fun i => (c i).2⟩

private def innerCoefficientEquiv (i : Fin m)
    {X Y : letI := (Topo).topology
      SmoothRep.{0, uF, max uF uV} ℂ ((SR i).Levi F.Carrier)}
    (h : X = Y) : (X : Type (max uF uV)) ≃ₗ[ℂ] (Y : Type (max uF uV)) := by
  subst Y
  exact LinearEquiv.refl ℂ _

private abbrev innerEvaluation (i : Fin m)
    (A : letI := (Topo).topology
      SmoothRep.{0, uF, max uF uV} ℂ ((SR i).Levi F.Carrier)) :=
  letI := (Topo).topology
  letI := (Topo).generalLinearTopologicalGroup ((BS).size i)
  Induction.FiniteProductTensorBijective.evalLinear ((SR i).parabolic F.Carrier)
    (twist ((Topo).parabolicHalfModulus (SR i)) (A.representation.comp ((SR i).leviProjection F.Carrier)))
    1

/-- Evaluate a centered inner inclusion at the identity of its block. -/
def centeredSegmentInclusionEval {J : Blocks.{uF, max uF uV} Topo BS}
    (i : Fin m) (b : CenteredSegmentInclusion n k δ J i) :
    (J i : Type (max uF uV)) →ₗ[ℂ] BlockTensor Topo (SR i) (fun _ => δ i) :=
  letI := (Topo).topology
  (innerEvaluation n k i (FiniteTensor.externalSmoothObject
    (twistedBlocks Topo (SR i) (fun _ => δ i) (fun c => centeredParameter k i c.rev)))).comp
      b.toLinearMap

private theorem innerEvaluation_transport (J : Blocks.{uF, max uF uV} Topo BS) (i : Fin m)
    {X Y : letI := (Topo).topology
      SmoothRep.{0, uF, max uF uV} ℂ ((SR i).Levi F.Carrier)}
    (h : X = Y) (b : {b : localBlockMap n k J i Y // Function.Injective b})
    (z : J i) :
    innerCoefficientEquiv n k i h
      (innerEvaluation n k i X ((transportLocalBlockInclusion n k J i h b).1 z)) =
    innerEvaluation n k i Y (b.1 z) := by
  subst Y
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Regroup the reversed fine tensor into the centered coefficient tensors of its segments. -/
def reversedSegmentTensorRegroup :
    BlockTensor Topo CS fineBlocks ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun i : Fin m => BlockTensor Topo (SR i) (fun _ => δ i)) :=
  letI := (Topo).topology
  (FiniteTensor.glRefinementLinearEquiv F Topo CS BS SR pos hsize
    (twistedBlocks Topo CS fineBlocks (fineParameter 0))).trans
      (PiTensorProduct.congr (fun i => innerCoefficientEquiv n k i
        (orderedRefinementTensorFactors_reversedSegment n k w' δ i)))

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Regrouping the fixed coefficient map evaluates each centered local inclusion at one. -/
theorem reversedSegmentTensorRegroup_fixedCoefficient_tprod
    {J : Blocks.{uF, max uF uV} Topo BS}
    (b : ∀ i, CenteredSegmentInclusion n k δ J i)
    (hb : ∀ i, Function.Injective (b i)) (z : ∀ i : Fin m, J i) :
    reversedSegmentTensorRegroup n k w' δ
      (fixedRefinementCoefficientMap Topo CS BS SR pos hsize
        (fixedReversedSegmentStageMapsOf n k w' δ b hb).1 (PiTensorProduct.tprod ℂ z)) =
    PiTensorProduct.tprod ℂ (fun i => centeredSegmentInclusionEval n k δ i (b i) (z i)) := by
  let := (Topo).topology
  let A := orderedRefinementTensorFactors F Topo CS BS SR pos hsize
    (twistedBlocks Topo CS fineBlocks (fineParameter 0))
  let E := FiniteTensor.glRefinementLinearEquiv F Topo CS BS SR pos hsize
    (twistedBlocks Topo CS fineBlocks (fineParameter 0))
  let C := fun i => innerCoefficientEquiv n k i
    (orderedRefinementTensorFactors_reversedSegment n k w' δ i)
  let f := (fixedReversedSegmentStageMapsOf n k w' δ b hb).1
  let D := fun i => innerEvaluation n k i (A i)
  let M := fun i => (f i).toLinearMap
  change PiTensorProduct.congr C
    (E (E.symm (PiTensorProduct.map D (PiTensorProduct.map M (PiTensorProduct.tprod ℂ z))))) = _
  rw [LinearEquiv.apply_symm_apply, PiTensorProduct.map_tprod]
  erw [PiTensorProduct.map_tprod D _, PiTensorProduct.congr_tprod C _]
  apply congrArg (PiTensorProduct.tprod ℂ)
  funext i
  exact innerEvaluation_transport n k J i
    (orderedRefinementTensorFactors_reversedSegment n k w' δ i) ⟨b i, hb i⟩ (z i)

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The regrouped coefficient map is the tensor of the centered inner evaluations. -/
theorem reversedSegmentTensorRegroup_fixedCoefficient
    {J : Blocks.{uF, max uF uV} Topo BS}
    (b : ∀ i, CenteredSegmentInclusion n k δ J i) (hb : ∀ i, Function.Injective (b i)) :
    (reversedSegmentTensorRegroup n k w' δ).toLinearMap.comp
      (fixedRefinementCoefficientMap Topo CS BS SR pos hsize
        (J := J) (ξ := fineBlocks) (v := fineParameter 0)
        (fixedReversedSegmentStageMapsOf n k w' δ b hb).1) =
    PiTensorProduct.map (fun i => centeredSegmentInclusionEval n k δ i (b i)) := by
  let M := fun i => centeredSegmentInclusionEval n k δ i (b i)
  exact PiTensorProduct.ext (MultilinearMap.ext fun z =>
    (reversedSegmentTensorRegroup_fixedCoefficient_tprod n k w' δ b hb z).trans
      (PiTensorProduct.map_tprod M z).symm)

private theorem rankCastLinearEquiv_heq {r s : ℕ} (h : r = s)
    (A : letI := (Topo).topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear s F.Carrier))
    (v : A) : HEq (FiniteTensor.rankCastLinearEquiv F Topo h A v) v := by
  cases h
  rfl

private theorem innerCoefficientEquiv_tprod (i : Fin m)
    {X Y : Blocks.{uF, max uF uV} Topo (SR i)} (h : X = Y)
    (h' : letI := (Topo).topology
      FiniteTensor.externalSmoothObject X = FiniteTensor.externalSmoothObject Y)
    (v : ∀ c, X c) (z : ∀ c, Y c) (hz : ∀ c, HEq (v c) (z c)) :
    innerCoefficientEquiv n k i h' (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ z := by
  subst Y
  have hv : v = z := funext fun c => eq_of_heq (hz c)
  subst z
  rfl

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- On pure tensors, the regrouping keeps each occurrence in its original segment and position. -/
theorem reversedSegmentTensorRegroup_tprod
    (v : ∀ j, fineBlocks j) (z : ∀ (i : Fin m), Fin (k i + 1) → δ i)
    (hz : ∀ i c, HEq (v (pos ⟨i, c⟩)) (z i c)) :
    reversedSegmentTensorRegroup n k w' δ (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => PiTensorProduct.tprod ℂ (z i)) := by
  let := (Topo).topology
  let ξ := twistedBlocks Topo CS fineBlocks (fineParameter 0)
  let E := FiniteTensor.glRefinementLinearEquiv F Topo CS BS SR pos hsize ξ
  let C := fun i => innerCoefficientEquiv n k i
    (orderedRefinementTensorFactors_reversedSegment n k w' δ i)
  change PiTensorProduct.congr C (E (PiTensorProduct.tprod ℂ v)) = _
  erw [FiniteTensor.glRefinementLinearEquiv_tprod F Topo CS BS SR pos hsize ξ v,
    PiTensorProduct.congr_tprod C _]
  apply congrArg (PiTensorProduct.tprod ℂ)
  funext i
  let X : Blocks.{uF, max uF uV} Topo (SR i) := fun c =>
    (hsize ⟨i, c⟩).symm ▸ ξ (pos ⟨i, c⟩)
  let Y := twistedBlocks Topo (SR i) (fun _ => δ i) (fun c => centeredParameter k i c.rev)
  have h : X = Y := funext (reversedSegmentFactor_eq n k w' δ i)
  exact innerCoefficientEquiv_tprod n k i h
    (orderedRefinementTensorFactors_reversedSegment n k w' δ i) _ (z i) (fun c =>
      (rankCastLinearEquiv_heq (hsize ⟨i, c⟩) (ξ (pos ⟨i, c⟩)) (v (pos ⟨i, c⟩))).trans (hz i c))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The shifted inner maps remain injective and use the same coefficient
map at the identity for every choice of segment centers. -/
theorem exists_reversedSegmentStageMaps
    {J : Blocks.{uF, max uF uV} Topo BS}
    (f₀ : FixedRefinementStageMaps Topo CS BS SR pos hsize
      (J := J) (ξ := fineBlocks) (v := fineParameter 0))
    (hf₀ : ∀ i, Function.Injective (f₀ i)) (t : Fin m → ℂ) :
    ∃ f : RefinementStageMaps Topo CS BS SR pos hsize (π := J) (ξ := fineBlocks)
      (s := t) (t := fineParameter t),
      (∀ i, Function.Injective (f i)) ∧ ∀ z : BlockTensor Topo BS J,
        refinementCoefficientMap Topo CS BS SR pos hsize f z =
          fixedRefinementCoefficientMap Topo CS BS SR pos hsize f₀ z :=
  exists_shiftedRefinementStageMaps Topo CS BS SR pos hsize (s := t) f₀
    (reversedSegmentParameter_eq_add n k w' t) hf₀

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The centered evaluations identify the ordered-refinement map among maps
into the reversed fine induction. -/
theorem orderedRefinementInducedMap_eq_of_centeredSegmentEval
    {J : Blocks.{uF, max uF uV} Topo BS}
    (b : ∀ i, CenteredSegmentInclusion n k δ J i) (hb : ∀ i, Function.Injective (b i))
    (t : Fin m → ℂ)
    (f : RefinementStageMaps Topo CS BS SR pos hsize (π := J) (ξ := fineBlocks)
      (s := t) (t := fineParameter t))
    (hf : ∀ z, refinementCoefficientMap Topo CS BS SR pos hsize f z =
      fixedRefinementCoefficientMap Topo CS BS SR pos hsize
        (fixedReversedSegmentStageMapsOf n k w' δ b hb).1 z)
    (R : InducedMap Topo BS J t fineBlocks (fineParameter t))
    (hR : ∀ v g, reversedSegmentTensorRegroup n k w' δ (inducedEval (π := fineBlocks)
        (s := fineParameter t) (R v) g) =
      (PiTensorProduct.map (fun i => centeredSegmentInclusionEval n k δ i (b i)))
        (inducedEval (π := J) (s := t) v g)) :
    orderedRefinementInducedMap Topo CS BS SR pos hsize
      (reversedSegmentShape_index n k w') f = R := by
  let := (Topo).topology
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let z := inducedEval (π := J) (s := t) v g
  apply (reversedSegmentTensorRegroup n k w' δ).injective
  change reversedSegmentTensorRegroup n k w' δ
      (inducedEval (orderedRefinementInducedMap Topo CS BS SR pos hsize
        (reversedSegmentShape_index n k w') f v) g) =
    reversedSegmentTensorRegroup n k w' δ (inducedEval (R v) g)
  rw [orderedRefinementInducedMap_eval, hf, hR]
  exact DFunLike.congr_fun (reversedSegmentTensorRegroup_fixedCoefficient n k w' δ b hb) z

end Langlands.NormalizedIntertwining
