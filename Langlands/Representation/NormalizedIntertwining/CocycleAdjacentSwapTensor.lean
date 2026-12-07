import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentIntegralStages
import Langlands.Representation.CuspidalSupport.AdjacentMergedTensor

/-! # Tensor regrouping under an adjacent swap -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric Parabolic

universe uF uV uI

private def fiberCast {ι : Type uI} (V : ι → Type uV)
    [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)] {a b : ι}
    (h : a = b) : V a ≃ₗ[ℂ] V b := by
  cases h
  exact LinearEquiv.refl ℂ _

private theorem fiberCast_apply {ι : Type uI} (V : ι → Type uV)
    [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)] {a b : ι}
    (h : a = b) (v : ∀ a, V a) : fiberCast V h (v a) = v b := by
  cases h
  rfl

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} (B : BlockShape N) {i j : Fin B.length} (hij : i.val + 1 = j.val)
  (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)

local notation "bound" => (Eq.mp (congrArg (· < B.length) hij.symm) j.isLt)
local notation "t" => (Equiv.swap i j)
local notation "B'" => permutedShape B (t)
local notation "π'" => permutedBlocks (T := T) (B := B) (t) π
local notation "s'" => permutedParameter (B := B) (t) s
local notation "D" => B.adjacentMerge i.val bound
local notation "R" => B.adjacentRefinement i.val bound
local notation "e" => B.adjacentBlockEquiv i.val bound
local notation "A" => adjacentTensorFactors B i.val bound π s
local notation "A'" => adjacentTensorFactors (B') i.val bound (π') (s')

/-- In the adjacent refinement the global swap reverses the labels in each
inner block. Reversal fixes the unique label in every singleton. -/
theorem adjacentSwap_blockLabel (a : Fin (D).length) (b : Fin ((R) a).length) :
    e ⟨a, Fin.rev b⟩ = (t).symm (e ⟨a, b⟩) := by
  have hright : (⟨i.val + 1, bound⟩ : Fin B.length) = j := Fin.ext hij
  have hswap : B.adjacentSwap i.val bound = t := congrArg (Equiv.swap i) hright
  exact (B.adjacentBlockEquiv_rev i.val bound a b).trans
    (congrArg (fun σ : Equiv.Perm (Fin B.length) => σ (e ⟨a, b⟩))
      (hswap.trans (Equiv.symm_swap i j).symm))

/-- The change of inducing tensor in a single factor of the common merged Levi. -/
def adjacentSlotValueSwap (a : Fin (D).length) :
    ((A a).obj : Type uV) ≃ₗ[ℂ] ((A' a).obj : Type uV) := by
  let := T.topology
  let V (b : Fin B.length) := (π b : Type uV)
  change PiTensorProduct ℂ (fun b : Fin ((R) a).length => V (e ⟨a, b⟩)) ≃ₗ[ℂ]
    PiTensorProduct ℂ (fun b : Fin ((R) a).length => V ((t).symm (e ⟨a, b⟩)))
  exact (PiTensorProduct.reindex ℂ _ Fin.revPerm).trans
    (PiTensorProduct.congr (fun b => fiberCast V (adjacentSwap_blockLabel B hij a b)))

/-- A slot equivalence moves the entries of a pure tensor to the exchanged order. -/
theorem adjacentSlotValueSwap_tprod (a : Fin (D).length)
    (v : ∀ b, π b) :
    adjacentSlotValueSwap B hij π s a (PiTensorProduct.tprod ℂ (fun b => v (e ⟨a, b⟩))) =
      PiTensorProduct.tprod ℂ (fun b => v ((t).symm (e ⟨a, b⟩))) := by
  let V (b : Fin B.length) := (π b : Type uV)
  change ((PiTensorProduct.reindex ℂ (fun b : Fin ((R) a).length => V (e ⟨a, b⟩))
      (Fin.revPerm : Equiv.Perm (Fin ((R) a).length))).trans
      (PiTensorProduct.congr (fun b : Fin ((R) a).length =>
        fiberCast V (adjacentSwap_blockLabel B hij a b))))
        (PiTensorProduct.tprod ℂ (fun b : Fin ((R) a).length => v (e ⟨a, b⟩))) = _
  simp only [LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod, PiTensorProduct.congr_tprod]
  exact congrArg (PiTensorProduct.tprod ℂ)
    (funext fun b => fiberCast_apply V (adjacentSwap_blockLabel B hij a b) v)

/-- Regrouping a pure tensor gives the pure tensors in the refined slots. -/
theorem adjacentTensorRegroup_tprod (v : ∀ b, π b) :
    adjacentTensorRegroup B i.val bound π s (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun a => PiTensorProduct.tprod ℂ (fun b => v (e ⟨a, b⟩))) := by
  let σ := twistedBlocks T B π s
  exact FiniteTensor.glRefinementLinearEquiv_tprod F T B D R e (B.adjacentBlock_size i.val bound)
    σ v

/-- Reindexing before regrouping gives the tensor product of the slot
reindexings after regrouping. -/
theorem adjacentTensorRegroup_swap (v : BlockTensor T B π) :
    adjacentTensorRegroup (B') i.val bound (π') (s') (tensorReindex π (t) v) =
      PiTensorProduct.congr (adjacentSlotValueSwap B hij π s)
        (adjacentTensorRegroup B i.val bound π s v) := by
  let E := tensorReindex (T := T) (B := B) π (t)
  let H := adjacentTensorRegroup B i.val bound π s
  let H' := adjacentTensorRegroup (B') i.val bound (π') (s')
  let K := PiTensorProduct.congr (adjacentSlotValueSwap B hij π s)
  have h : H'.toLinearEquiv.toLinearMap.comp E.toLinearMap =
      K.toLinearMap.comp H.toLinearEquiv.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change H' (E (PiTensorProduct.tprod ℂ x)) =
      K (H (PiTensorProduct.tprod ℂ x))
    have hE : E (PiTensorProduct.tprod ℂ x) =
        PiTensorProduct.tprod ℂ (fun a => x ((t).symm a)) :=
      PiTensorProduct.reindex_tprod (t) x
    have hH := adjacentTensorRegroup_tprod B hij π s x
    have hH' := adjacentTensorRegroup_tprod (B') hij (π') (s') (fun a => x ((t).symm a))
    have hK := PiTensorProduct.congr_tprod (adjacentSlotValueSwap B hij π s)
      (fun a => PiTensorProduct.tprod ℂ (fun b => x (e ⟨a, b⟩)))
    refine ((congrArg (fun y => H' y) hE).trans hH').trans ?_
    exact (congrArg (fun y => K y) hH |>.trans hK |>.trans
      (congrArg (PiTensorProduct.tprod ℂ) (funext fun a =>
        adjacentSlotValueSwap_tprod B hij π s a x))).symm
  exact DFunLike.congr_fun h v

end Langlands.NormalizedIntertwining
