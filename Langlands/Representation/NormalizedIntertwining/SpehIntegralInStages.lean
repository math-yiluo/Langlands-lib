import Langlands.Representation.Classification.IrreducibleProductEmbedding
import Langlands.Representation.NormalizedIntertwining.PresentationIntegralComparison
import Langlands.Representation.NormalizedIntertwining.SpehStageEvaluationReindexing

/-! Standard integrals on inductions of block embeddings. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis Parabolic

universe uF uV

section Coordinates

variable {N : ℕ} (C B : BlockShape N) (S : BlockRefinement B)
  (e : ((i : Fin B.length) × Fin (S i).length) ≃ Fin C.length)
  (hs : ∀ a, (S a.1).size a.2 = C.size (e a))
  (hc : ∀ i j x, B.index i ((S i).index j x) =
    C.index (e ⟨i, j⟩) (Fin.cast (hs ⟨i, j⟩) x))
  (σ : Equiv.Perm (Fin B.length)) (τ : Equiv.Perm (Fin C.length))

local notation "B₁" => permutedShape B σ
local notation "C₁" => permutedShape C τ
local notation "S₁" => permutedRefinement B S σ
local notation "e₁" => permutedRefinementCoordinates C B S e σ τ
local notation "hs₁" => permutedRefinementCoordinates_size C B S e hs σ τ

include hc in
/-- An ordered refinement stays ordered when the coarse and fine reorderings
agree on ambient coordinates. -/
theorem permutedRefinementCoordinates_index
    (hperm : B.blockPermutation σ⁻¹ = C.blockPermutation τ⁻¹)
    (i : Fin (B₁).length) (j : Fin (S₁ i).length) (x : Fin ((S₁ i).size j)) :
    (B₁).index i ((S₁ i).index j x) = (C₁).index (e₁ ⟨i, j⟩) (Fin.cast (hs₁ ⟨i, j⟩) x) := by
  have hi := permutedRefinementCoordinates_apply_symm C B S e σ τ i j
  have hx : C.index (e ⟨σ⁻¹ i, j⟩) (Fin.cast (hs ⟨σ⁻¹ i, j⟩) x) =
      C.index (τ⁻¹ (e₁ ⟨i, j⟩)) (Fin.cast (hs₁ ⟨i, j⟩) x) :=
    congrArg C.indexEquiv (Sigma.ext hi.symm ((Fin.heq_ext_iff (congrArg C.size hi.symm)).mpr rfl))
  calc
    _ = B.blockPermutation σ⁻¹ (B.index (σ⁻¹ i) ((S (σ⁻¹ i)).index j x)) :=
      (B.blockPermutation_index σ⁻¹ i _).symm
    _ = C.blockPermutation τ⁻¹
        (C.index (τ⁻¹ (e₁ ⟨i, j⟩)) (Fin.cast (hs₁ ⟨i, j⟩) x)) := by
      rw [hperm, hc, hx]
    _ = _ := C.blockPermutation_index τ⁻¹ (e₁ ⟨i, j⟩) _

end Coordinates

section Integral

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) {N : ℕ} (C B : BlockShape N) (S : BlockRefinement B)
  (e : ((i : Fin B.length) × Fin (S i).length) ≃ Fin C.length)
  (hs : ∀ a, (S a.1).size a.2 = C.size (e a))
  (hc : ∀ i j x, B.index i ((S i).index j x) =
    C.index (e ⟨i, j⟩) (Fin.cast (hs ⟨i, j⟩) x))
  {π : Blocks.{uF, uV} T B} {ξ : Blocks.{uF, uV} T C}
  {s : Fin B.length → ℂ} {t : Fin C.length → ℂ}

local notation "ξt" => twistedBlocks T C ξ t
local notation "A" => orderedRefinementTensorFactors F T C B S e hs ξt

/-- Block intertwiners into the inner normalized inductions of a refinement. -/
abbrev RefinementStageMaps :=
  letI := T.topology
  ∀ i, (twistedBlocks T B π s i).representation.IntertwiningMap
    (RefinedInductionTensor.blockRepresentations F T B S A i)

variable (f : RefinementStageMaps T C B S e hs (π := π) (ξ := ξ) (s := s) (t := t))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Induce the block maps and then undo induction in stages. -/
def orderedRefinementInducedMap : InducedMap T B π s ξ t :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup N
  (orderedRefinementTensorInductionEquiv F T C B S e hs hc ξt).symm.toIntertwiningMap.comp
    (T.normalizedProductInducedMap B f)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Injective maps into the inner inductions give an injective map of the
outer induced representations. -/
theorem orderedRefinementInducedMap_injective (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (orderedRefinementInducedMap T C B S e hs hc f) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  exact (orderedRefinementTensorInductionEquiv F T C B S e hs hc ξt).symm.toLinearEquiv.injective.comp
    (T.normalizedParabolicInducedMap_injective B (FiniteTensor.externalMap f)
      (FiniteTensor.externalMap_injective f hf))

/-- The pointwise map on coefficients for the induced refinement map. -/
def refinementCoefficientMap : BlockTensor T B π →ₗ[ℂ] BlockTensor T C ξ :=
  let := T.topology
  (orderedRefinementTensorEvaluation T C B S e hs ξt).comp
    (PiTensorProduct.map (fun i => (f i).toLinearMap))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Evaluation of the induced refinement map is postcomposition with the
tensor of the block maps followed by evaluation in stages. -/
theorem orderedRefinementInducedMap_eval (v : induced T B π s) (g : GeneralLinear N F.Carrier) :
    inducedEval (π := ξ) (s := t) (orderedRefinementInducedMap T C B S e hs hc f v) g =
      refinementCoefficientMap T C B S e hs f (inducedEval (π := π) (s := s) v g) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  exact orderedRefinementTensorInductionEquiv_symm_eval T C B S e hs hc ξt
    (T.normalizedProductInducedMap B f v) g

variable (σ : Equiv.Perm (Fin B.length)) (τ : Equiv.Perm (Fin C.length))

local notation "B₁" => permutedShape B σ
local notation "C₁" => permutedShape C τ
local notation "S₁" => permutedRefinement B S σ
local notation "e₁" => permutedRefinementCoordinates C B S e σ τ
local notation "hs₁" => permutedRefinementCoordinates_size C B S e hs σ τ

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Carry each block map to its moved position using the canonical
equivalence of the inner inductions. -/
def permutedRefinementStageMaps : RefinementStageMaps T C₁ B₁ S₁ e₁ hs₁
    (π := permutedBlocks σ π) (ξ := permutedBlocks τ ξ)
    (s := permutedParameter σ s) (t := permutedParameter τ t) :=
  let := T.topology
  fun i => (permutedRefinementInnerEquiv T C B S e hs σ τ ξt i).toIntertwiningMap.comp
    (f (σ⁻¹ i))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem permutedRefinementStageMaps_injective
    (hf : ∀ i, Function.Injective (f i)) (i : Fin (B₁).length) :
    Function.Injective (permutedRefinementStageMaps T C B S e hs f σ τ i) :=
  (permutedRefinementInnerEquiv T C B S e hs σ τ ξt i).toLinearEquiv.injective.comp (hf (σ⁻¹ i))

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The two induced refinement maps have the same coefficient map after
the source and target tensors are written in the original order. -/
theorem permutedRefinementStageMaps_eval
    (z : BlockTensor T B₁ (permutedBlocks σ π)) :
    let r := PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
    let q := PiTensorProduct.reindex ℂ (fun i => (ξ i : Type uV)) τ
    refinementCoefficientMap T C₁ B₁ S₁ e₁ hs₁
        (permutedRefinementStageMaps T C B S e hs f σ τ) z =
      q (refinementCoefficientMap T C B S e hs f (r.symm z)) := by
  let := T.topology
  dsimp only
  let r := PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
  let m := PiTensorProduct.map (fun i => (f i).toLinearMap)
  let a := PiTensorProduct.reindex ℂ (RefinedInductionTensor.BlockFunctions F T B S A) σ
  let j := fun i =>
    (permutedRefinementInnerEquiv T C B S e hs σ τ ξt i).toLinearEquiv.toLinearMap
  let b := fun i : Fin (B₁).length => (f (σ⁻¹ i)).toLinearMap
  let V₁ := orderedRefinementTensorEvaluation T C₁ B₁ S₁ e₁ hs₁ (permutedBlocks τ ξt)
  have hcomp := PiTensorProduct.map_comp (f := b) (g := j)
  have hz : PiTensorProduct.map b z = a (m (r.symm z)) := by
    calc
      _ = PiTensorProduct.map b (r (r.symm z)) :=
        congrArg (PiTensorProduct.map b) (r.apply_symm_apply z).symm
      _ = _ := PiTensorProduct.map_reindex (fun i => (f i).toLinearMap) σ (r.symm z)
  have h := (DFunLike.congr_fun hcomp z).trans (congrArg (PiTensorProduct.map j) hz)
  exact (congrArg V₁ h).trans
    (orderedRefinementTensorEvaluation_reindex T C B S e hs σ τ ξt (m (r.symm z)))

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Standard integrals commute with induction of the block maps when the
coarse and fine permutations describe the same Weyl representative. -/
theorem IsIntertwiningIntegral.congr_orderedRefinement
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    (hperm : B.blockPermutation σ⁻¹ = C.blockPermutation τ⁻¹)
    {M : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)}
    {D : InducedMap T C ξ t (permutedBlocks τ ξ) (permutedParameter τ t)}
    (hM : letI := T.topology; letI := borel F.Carrier; IsIntertwiningIntegral ν.measure σ π s M)
    (hD : letI := T.topology; letI := borel F.Carrier; IsIntertwiningIntegral ν.measure τ ξ t D)
    (v : induced T B π s) :
    orderedRefinementInducedMap T C₁ B₁ S₁ e₁ hs₁
        (permutedRefinementCoordinates_index C B S e hs hc σ τ hperm)
        (permutedRefinementStageMaps T C B S e hs f σ τ) (M v) =
      D (orderedRefinementInducedMap T C B S e hs hc f v) := by
  let := T.topology
  let hc₁ := permutedRefinementCoordinates_index C B S e hs hc σ τ hperm
  let f₁ := permutedRefinementStageMaps T C B S e hs f σ τ
  let c := refinementCoefficientMap T C B S e hs f
  refine hM.congr_of_eval ν hD hperm
    (orderedRefinementInducedMap T C B S e hs hc f).toLinearMap
    (orderedRefinementInducedMap T C₁ B₁ S₁ e₁ hs₁ hc₁ f₁).toLinearMap c
    (orderedRefinementInducedMap_eval T C B S e hs hc f) ?_ v
  intro w g
  let z := inducedEval (π := permutedBlocks σ π) (s := permutedParameter σ s) w g
  let q := PiTensorProduct.reindex ℂ (fun i => (ξ i : Type uV)) τ
  apply q.injective
  rw [LinearEquiv.apply_symm_apply]
  refine (orderedRefinementInducedMap_eval T C₁ B₁ S₁ e₁ hs₁ hc₁ f₁ w g).trans ?_
  exact permutedRefinementStageMaps_eval T C B S e hs f σ τ z

end Integral

end Langlands.NormalizedIntertwining
