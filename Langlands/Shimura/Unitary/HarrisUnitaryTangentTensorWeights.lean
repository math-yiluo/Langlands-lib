import Langlands.Representation.Archimedean.TensorCircleWeights
import Langlands.Shimura.Unitary.HarrisUnitaryTangentWeights

/-! # Extremal circle weights in the Harris tangent tensor -/

noncomputable section

open scoped BigOperators TensorProduct
open Langlands.Archimedean Module

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ} {I : Type*} [DecidableEq I] (d : I)
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

local notation "Q" => harrisUnitaryStabilizerPair n I d
local notation "K" => LieSubalgebra.toSubmodule (HarishChandraPair.kAlgebra Q)
local notation "T" => HarrisUnitaryLieAlgebra n I ⧸ K
local notation "B" => Fin (n - 1) ⊕ Fin (n - 1)

/-- The diagonal circle acts on the tangent exterior power tensored with a
representation of the compact stabilizer. -/
def harrisUnitaryTangentTensorCircle (c : Fin n → ℤ) (q : ℕ)
    (τ : Representation ℂ (harrisUnitaryCompact n I d) W) :
    Representation ℂ Circle ((⋀[ℂ]^q T) ⊗[ℂ] W) :=
  ((Q).tangentExteriorAction q |>.tprod τ).comp (harrisUnitaryCompactCircle d c)

include d in
private theorem harrisUnitaryTangentExterior_basis_weight_le (hn : 1 < n) (c : Fin n → ℤ)
    {q : ℕ} (s : Set.powersetCard B q) :
    (∑ i ∈ s.val, harrisUnitaryTangentWeight hn c i) ≤ harrisUnitaryTangentTopWeight hn c := by
  let e := Fintype.equivFin B
  let _ : LinearOrder B := LinearOrder.lift' e e.injective
  let b := harrisUnitaryTangentBasis d hn
  have hmem := exteriorPower_basis_mem_circleWeightSpace b (harrisUnitaryTangentWeight hn c)
    (harrisUnitaryTangentBasis_mem_circleWeightSpace d hn c) s
  by_contra! h
  have hbot := harrisUnitaryTangentExterior_weightSpace_eq_bot d hn q h
  have he : b.exteriorPower q s ∈ (⊥ : Submodule ℂ _) := hbot ▸ hmem
  exact (b.exteriorPower q).ne_zero s ((Submodule.mem_bot ℂ).mp he)

variable {c : Fin n → ℤ} (τ : Representation ℂ (harrisUnitaryCompact n I d) W)

set_option maxHeartbeats 600000 in
/-- The extremal weight space of the Harris tangent tensor has the dimension of
the coefficient space at its upper bound in degree `n - 1`. In every other
degree the extremal weight space is zero. -/
theorem finrank_harrisUnitaryTangentTensorCircle_topWeight [FiniteDimensional ℂ W]
    (hn : 1 < n) (hc : Function.Injective c) (q : ℕ) {l : ℤ}
    (hl : ∀ k > l, circleWeightSpace (fun z => τ (harrisUnitaryCompactCircle d c z)) k = ⊥) :
    finrank ℂ
        (circleWeightSpace (V := (⋀[ℂ]^q T) ⊗[ℂ] W) (fun z => harrisUnitaryTangentTensorCircle d c q τ z)
          (harrisUnitaryTangentTopWeight hn c + l)) =
      if q = n - 1 then
        finrank ℂ (circleWeightSpace (fun z => τ (harrisUnitaryCompactCircle d c z)) l)
      else 0 := by
  let e := Fintype.equivFin B
  let _ : LinearOrder B := LinearOrder.lift' e e.injective
  let b := harrisUnitaryTangentBasis d hn
  let w (s : Set.powersetCard B q) := ∑ i ∈ s.val, harrisUnitaryTangentWeight hn c i
  have h := finrank_tensor_circleWeightSpace_top (b.exteriorPower q) w
    (exteriorPower_basis_mem_circleWeightSpace b (harrisUnitaryTangentWeight hn c)
      (harrisUnitaryTangentBasis_mem_circleWeightSpace d hn c))
    (harrisUnitaryTangentExterior_basis_weight_le d hn c) hl
  have he := finrank_harrisUnitaryTangentExterior_topWeight d hn hc q
  change finrank ℂ (circleWeightSpace (fun z => exteriorPower.map q
    ((Q).tangentAction (harrisUnitaryCompactCircle d c z))) (harrisUnitaryTangentTopWeight hn c)) =
    (if q = n - 1 then 1 else 0) at he
  rw [he] at h
  by_cases hq : q = n - 1
  · simp only [ite_eq_left hq, one_mul] at h ⊢
    exact h
  · simp only [ite_eq_right hq, zero_mul] at h ⊢
    exact h

/-- No Harris tangent tensor contains a circle weight above the sum of the
tangent upper bound and the coefficient upper bound. -/
theorem harrisUnitaryTangentTensorCircle_weightSpace_eq_bot (hn : 1 < n)
    (q : ℕ) {l m : ℤ} (hm : harrisUnitaryTangentTopWeight hn c + l < m)
    (hl : ∀ k > l, circleWeightSpace (fun z => τ (harrisUnitaryCompactCircle d c z)) k = ⊥) :
    circleWeightSpace (V := (⋀[ℂ]^q T) ⊗[ℂ] W) (fun z => harrisUnitaryTangentTensorCircle d c q τ z) m =
      ⊥ := by
  let e := Fintype.equivFin B
  let _ : LinearOrder B := LinearOrder.lift' e e.injective
  let b := harrisUnitaryTangentBasis d hn
  let w (s : Set.powersetCard B q) := ∑ i ∈ s.val, harrisUnitaryTangentWeight hn c i
  have h := tensor_circleWeightSpace_eq_bot_of_lt (b.exteriorPower q) w
    (exteriorPower_basis_mem_circleWeightSpace b (harrisUnitaryTangentWeight hn c)
      (harrisUnitaryTangentBasis_mem_circleWeightSpace d hn c))
    (harrisUnitaryTangentExterior_basis_weight_le d hn c) hl hm
  exact h

end Langlands.Shimura
