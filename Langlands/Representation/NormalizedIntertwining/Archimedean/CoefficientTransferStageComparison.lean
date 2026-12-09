import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedCoefficientRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.StageAlgebra

/-! # Agreement of compact-picture coefficient transfers -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {s : Fin B.length → ℂ}

private theorem tensorOp_eq_tensorMap
    {U : ∀ i : Fin B.length, Submodule ℂ (GeneralLinear (B.size i) F → ℂ)}
    {L M : ∀ i : Fin B.length, (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (GeneralLinear (B.size i) F → ℂ)}
    (he : ∀ i u, u ∈ U i → L i u = M i u)
    {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) :
    tensorOp L φ = StageTensor.tensorMap M φ := by
  refine leviSpan_induction (p := fun ψ => tensorOp L ψ = StageTensor.tensorMap M ψ)
    ?_ (by simp only [map_zero]) ?_ ?_ hφ
  · intro w hw
    rw [tensorOp_prodFun]
    change (fun m => ∏ i, L i (w i) (m i)) = StageTensor.tensorMap M (fun m => ∏ i, w i (m i))
    rw [StageTensor.tensorMap_prod]
    exact funext fun m => Finset.prod_congr rfl fun i _ => congrFun (he i (w i) (hw i)) (m i)
  · intro u v hu hv
    simp only [map_add, hu, hv]
  · intro z v hv
    simp only [map_smul, hv]

/-- The two compact-picture constructions of an induced coefficient map give
the same scalar function when their block maps agree on the coefficient spaces
of the input slices. -/
theorem TransferData.transfer_eq_stageMap
    {V : ∀ i : Fin B.length, Submodule ℂ (GeneralLinear (B.size i) F → ℂ)}
    (T : TransferData F B s V) (κ : CompactFactor F N)
    (M : ∀ i : Fin B.length, (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (GeneralLinear (B.size i) F → ℂ))
    (he : ∀ i u, u ∈ T.U i → T.L i u = M i u)
    {f : GeneralLinear N F → ℂ} (hf : f ∈ T.S)
    (hs : Stages.IsSliceEquivariant B s (StageTensor.tensorMap M) f) :
    T.transfer κ f = Stages.stageMap B s (StageTensor.tensorMap M) f := by
  apply TransferData.transfer_eq_of_compactSlice T κ
  · intro u hu g
    exact Stages.stageMap_unipotent_coarse hs hu g
  · intro k hk
    rw [Stages.slice_stageMap_of_compact hs hk]
    exact (tensorOp_eq_tensorMap he (T.slice_mem_of_mem_compact hf hk)).symm

end Langlands.NormalizedIntertwining.Archimedean
