import Langlands.Representation.NormalizedIntertwining.Archimedean.CoefficientTransferStageComparison
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinementCoefficientMaps
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientChamber

/-! # The source coefficient transfer for a segment quotient -/

noncomputable section

open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Geometric LeviTensor Stages

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {m : ℕ} (n k : Fin m → ℕ)
  (π : ∀ i, Block F (n i + 1)) (J : Blocks F (segmentBlockShape n k))

local notation "Bseg" => segmentBlockShape n k

variable (ψ : ∀ i, Fin (k i + 1) → ℂ)
  (T : ∀ i, (J i).KFinite →ₗ[ℂ]
    inducedKFinite (segInner' n k π i) (permutedParameter Fin.revPerm (ψ i)))
  (hT : ∀ i, T i ∈ HarishChandraPair.coefficientIntertwiners (J i).gkRep (J i).gkLie
    (inducedRep (segInner' n k π i) (permutedParameter Fin.revPerm (ψ i)))
    (inducedLie (segInner' n k π i) (permutedParameter Fin.revPerm (ψ i))))
  (C : BlockRefinement (segmentBlockShape n k)) (δ : ∀ i, Blocks F (C i))
  (v : ∀ i, Fin (C i).length → ℝ)
  (E : ∀ i, (J i).KFinite →ₗ[ℂ] inducedKFinite (δ i) (fun j => (v i j : ℂ)))
  (hE : ∀ i, E i ∈ HarishChandraPair.coefficientIntertwiners
    (J i).gkRep (J i).gkLie (inducedRep (δ i) fun j => (v i j : ℂ))
    (inducedLie (δ i) fun j => (v i j : ℂ)))

set_option maxHeartbeats 600000 in
/-- The source segment realization and the forward coefficient transfer agree as
scalar functions when their embeddings of each quotient have the same scalar values. -/
theorem segE_eq_refinementCoefficientMap
    (κ : CompactFactor F (∑ i, (k i + 1) * (n i + 1)))
    (he : ∀ i (u : (J i).KFinite), (E i u).val = (T i u).val)
    (s : Fin m → ℂ) (f : inducedKFinite J s) :
    ((segE T hT s).1 f).val = ((refinementCoefficientMap J C δ v E hE κ s).1 f).val := by
  rw [segE_apply (T := T) hT s f, refinementCoefficientMap_apply_coe J C δ v E hE κ s f]
  symm
  let D := refinementForwardTransferData J C δ v s E hE
  have hL (i : Fin m) (u : GeneralLinear ((Bseg).size i) F → ℂ) (hu : u ∈ D.U i) :
      D.L i u = segTE T i u := by
    let u₀ : (J i).KFinite := ⟨u, hu⟩
    exact (refinementForwardTransferData_L_apply J C δ v s E hE i u₀).trans
      ((he i u₀).trans (segTE_apply (T := T) i hu).symm)
  have hs : IsSliceEquivariant Bseg s (StageTensor.tensorMap (segTE T)) f :=
    isSliceEquivariant_tensorMap (Z := fun i => (J i).KFinite)
      (fun i u hu g hg => segTE_rightTranslation hT i hu hg)
      (fun _ hk => slice_mem_prodSpan_kFinite f.2 hk)
  exact TransferData.transfer_eq_stageMap D κ (segTE T) hL f.2 hs

private theorem exists_blockCoefficientMap_of_eq {d : ℕ} (J₀ : Block F d)
    {A A' : BlockShape d} {ρ : Blocks F A} {ρ' : Blocks F A'}
    {a : Fin A.length → ℂ} {a' : Fin A'.length → ℂ}
    (hA : A = A') (hρ : HEq ρ ρ') (ha : HEq a a')
    (M : J₀.KFinite →ₗ[ℂ] inducedKFinite ρ a)
    (hM : M ∈ HarishChandraPair.coefficientIntertwiners J₀.gkRep J₀.gkLie
      (inducedRep ρ a) (inducedLie ρ a)) (hi : Function.Injective M) :
    ∃ M' : J₀.KFinite →ₗ[ℂ] inducedKFinite ρ' a',
      M' ∈ HarishChandraPair.coefficientIntertwiners J₀.gkRep J₀.gkLie
        (inducedRep ρ' a') (inducedLie ρ' a') ∧
      Function.Injective M' ∧ ∀ u, (M' u).val = (M u).val := by
  cases hA
  cases hρ
  cases ha
  exact ⟨M, hM, hi, fun _ => rfl⟩

variable (x : Fin m → ℝ)

local notation "C₀" => segmentRefinement n k
local notation "δ₀" => (fun i (_ : Fin (k i + 1)) => π i)
local notation "v₀" => reversedSegmentOffset k x

include hT in
set_option maxHeartbeats 450000 in
/-- The embeddings into the reversed repeated inductions can be read in the
unpermuted uniform shapes, with the reversed real shifts. -/
theorem exists_segmentQuotientCoefficientMaps
    (hψ : ∀ i a, permutedParameter (B := segRef n k i) Fin.revPerm (ψ i) a = (v₀ i a : ℂ))
    (hi : ∀ i, Function.Injective (T i)) :
    ∃ M : ∀ i, (J i).KFinite →ₗ[ℂ]
        inducedKFinite (B := C₀ i) (δ₀ i) (fun a => (v₀ i a : ℂ)),
      (∀ i, M i ∈ HarishChandraPair.coefficientIntertwiners (J i).gkRep (J i).gkLie
        (inducedRep (B := C₀ i) (δ₀ i) (fun a => (v₀ i a : ℂ)))
        (inducedLie (B := C₀ i) (δ₀ i) (fun a => (v₀ i a : ℂ)))) ∧
      (∀ i, Function.Injective (M i)) ∧ ∀ i u, (M i u).val = (T i u).val := by
  have hex (i : Fin m) :=
    exists_blockCoefficientMap_of_eq (J i) (A := segRef' n k i) (A' := C₀ i)
      (ρ := segInner' n k π i) (ρ' := δ₀ i)
      (a := permutedParameter (B := segRef n k i) Fin.revPerm (ψ i)) (a' := fun a => (v₀ i a : ℂ))
      (permutedShape_segmentRefinement' n k i) HEq.rfl (heq_of_eq (funext (hψ i)))
      (T i) (hT i) (hi i)
  choose M hM hMi hMval using hex
  exact ⟨M, hM, hMi, hMval⟩

end Langlands.NormalizedIntertwining.Archimedean
