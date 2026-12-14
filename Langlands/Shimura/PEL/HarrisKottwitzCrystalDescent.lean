import Langlands.Shimura.PEL.HarrisKottwitzCrystalFrame
import Langlands.Shimura.Unitary.KottwitzSplitChartDescent

/-! # Cyclic descent for the crystalline realization -/

noncomputable section
open AlgebraicGeometry Langlands.AbelianScheme
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount
open AlgebraInvolution KottwitzLocal

variable {p r : ℕ} [Fact p.Prime] {J : Type} [Field J] [Algebra ℚ J] [Algebra ℚ_[p] J]
    [IsScalarTower ℚ ℚ_[p] J] (σ : J ≃ₐ[ℚ_[p]] J)
local notation "inc" => (IsScalarTower.toAlgHom ℚ ℚ_[p] J)
set_option quotPrecheck false
local notation "τ" => (σ.restrictScalars ℚ).toAlgHom

section
variable {F A : Type} [CommRing F] [Algebra ℚ F] [Ring A] [Algebra ℚ A]

/-- The sum of the translates of a tensor under the coefficient automorphism. -/
def cyclicTensorSum (r : ℕ) (x : J ⊗[ℚ] F) : J ⊗[ℚ] F :=
  ∑ i ∈ Finset.range r, changeCoefficients ((σ ^ i).restrictScalars ℚ).toAlgHom x

private theorem translate_succ (x : J ⊗[ℚ] F) (i : ℕ) :
    changeCoefficients ((σ ^ (i+1)).restrictScalars ℚ).toAlgHom x =
      changeCoefficients τ (changeCoefficients ((σ ^ i).restrictScalars ℚ).toAlgHom x) := by
  rw [pow_succ']
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private theorem translate_zero (x : J ⊗[ℚ] F) :
    changeCoefficients ((σ ^ 0).restrictScalars ℚ).toAlgHom x = x := by
  rw [pow_zero]
  change changeCoefficients (AlgHom.id ℚ J) x = x
  rw [changeCoefficients_id]; rfl

theorem cyclicTensorSum_descends (hσ : BaseChange.IsCyclicAlgebra σ r) (x : J ⊗[ℚ] F) :
    cyclicTensorSum σ r x ∈ Set.range (changeCoefficients (A := F) inc) := by
  have hf : changeCoefficients τ (cyclicTensorSum σ r x) = cyclicTensorSum σ r x := by
    have he := Finset.sum_range_succ' (fun i =>
      changeCoefficients ((σ ^ i).restrictScalars ℚ).toAlgHom x) r
    rw [Finset.sum_range_succ, hσ.pow_eq_one] at he
    simp only [translate_succ, translate_zero] at he
    unfold cyclicTensorSum
    rw [map_sum]
    apply add_right_cancel (b := x)
    have h₀ := translate_zero σ x
    rw [pow_zero] at h₀
    rw [h₀] at he
    exact he.symm
  rw [show changeCoefficients τ = Algebra.TensorProduct.map τ (AlgHom.id ℚ F) from rfl,
    tensorProductMap_id_eq_rTensor] at hf
  obtain ⟨y,hy⟩ := rTensor_mem_range_of_fixed (inc).toLinearMap (τ).toLinearMap
    (fun z hz => hσ.2.2.2.2 z hz) _ hf
  exact ⟨y, (tensorProductMap_id_eq_rTensor inc y).trans hy⟩

/-- A stable kernel is detected on the base field. A nonzero vector can be
normalized in one coordinate before summing its translates. -/
theorem cyclicTensor_injective (hσ : BaseChange.IsCyclicAlgebra σ r)
    (f : J ⊗[ℚ] F →ₐ[J] J ⊗[ℚ] A)
    (hker : ∀ x, f x = 0 → f (changeCoefficients τ x) = 0)
    (hin : Function.Injective (fun y : ℚ_[p] ⊗[ℚ] F => f (changeCoefficients inc y))) :
    Function.Injective f := by
  classical
  let : CharZero J := Algebra.charZero_of_charZero ℚ_[p] J
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  by_contra hn
  let b := Module.Free.chooseBasis ℚ F
  let B := b.baseChange J
  obtain ⟨i,hi⟩ : ∃ i, B.coord i x ≠ 0 := by
    by_contra! h
    apply hn
    apply B.repr.injective
    rw [map_zero]
    exact Finsupp.ext h
  let y := (B.coord i x)⁻¹ • x
  have hy : f y = 0 := by unfold y; rw [map_smul, hx, smul_zero]
  have hz : f (cyclicTensorSum σ r y) = 0 := by
    rw [cyclicTensorSum, map_sum]
    refine Finset.sum_eq_zero fun n hn => ?_
    clear hn
    induction n with
    | zero => rw [translate_zero, hy]
    | succ n ih => rw [translate_succ]; exact hker _ ih
  obtain ⟨u, hu⟩ := cyclicTensorSum_descends σ hσ y
  have hu₀ : u = 0 := hin (by dsimp only; rw [hu, hz, map_zero, map_zero])
  rw [hu₀, map_zero] at hu
  have hcoord (n : ℕ) (t : J ⊗[ℚ] F) :
      B.coord i (changeCoefficients ((σ ^ n).restrictScalars ℚ).toAlgHom t) =
        ((σ ^ n).restrictScalars ℚ).toAlgHom (B.coord i t) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul a c =>
      change (b.baseChange J).repr _ i = ((σ ^ n).restrictScalars ℚ).toAlgHom ((b.baseChange J).repr _ i)
      rw [changeCoefficients_tmul, Module.Basis.baseChange_repr_tmul,
        Module.Basis.baseChange_repr_tmul, Algebra.smul_def, Algebra.smul_def, _root_.map_mul, AlgHom.commutes]
  have hy₁ : B.coord i y = 1 := by unfold y; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hi]
  have he := congrArg (B.coord i) hu
  simp only [cyclicTensorSum, map_sum, map_zero, hcoord, hy₁, _root_.map_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at he
  exact (Nat.cast_ne_zero.mpr hσ.pos.ne' : (r : J) ≠ 0) he.symm
end

namespace CrystalFrame
variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {B : AbelianScheme (Spec (CommRingCat.of k))} {Δ : VirtualDieudonne p k}
    {K : Type} [Field K] [NumberField K]
    {A : Type} [Ring A] [Algebra ℚ A] [Algebra K A]
    {a : A →ₐ[ℚ] End0 B} {π : End0 B} (T : FrobeniusAlgebra K a π)
    {N : J ⊗[ℚ] A} (e : CrystalFrame Δ (a := a) (π := π) N)
    (d : (J ⊗[ℚ] A)ˣ)

omit [PerfectRing k p] in
theorem rational_twisted (hd : d.val * changeCoefficients τ N = N * d.val) (s : T.carrier) :
    d.val * changeCoefficients τ (e.rational T s) = e.rational T s * d.val := by
  have hs : s ∈ Algebra.adjoin K {T.gen} := by rw [T.adjoin]; trivial
  induction hs using Algebra.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.mp hy, e.rational_gen]; exact hd
  | algebraMap b =>
    rw [e.rational_center, changeCoefficients_tmul, _root_.map_one]
    generalize d.val = x
    induction x using TensorProduct.inductionOn with
    | tmul t u => simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.commutes b u]
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | add s t _ _ hs ht => rw [map_add, map_add, mul_add, hs, ht, add_mul]
  | mul s t _ _ hs ht => rw [_root_.map_mul, _root_.map_mul, ← mul_assoc, hs, mul_assoc, ht, mul_assoc]

/-- Rotation of the period multiplier makes the kernel stable under Frobenius. -/
theorem realization_injective (hσ : BaseChange.IsCyclicAlgebra σ r)
    (hd : d.val * changeCoefficients τ N = N * d.val) : Function.Injective (e.realization T) := by
  refine cyclicTensor_injective σ hσ _ ?_ (e.padic_injective T)
  intro x hx
  have ht : d.val * changeCoefficients τ (e.realization T x) =
      e.realization T (changeCoefficients τ x) * d.val := by
    clear hx
    induction x using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, mul_add, add_mul, hu, hv]
    | tmul b s =>
      rw [changeCoefficients_tmul, e.realization_tmul, e.realization_tmul,
        Algebra.smul_def, Algebra.smul_def, _root_.map_mul]
      have hc : changeCoefficients (A := A) τ (algebraMap J (J ⊗[ℚ] A) b) =
          algebraMap J (J ⊗[ℚ] A) (τ b) := rfl
      rw [hc, ← mul_assoc, ← Algebra.commutes, mul_assoc, e.rational_twisted σ T d hd, mul_assoc]
  rw [hx, map_zero, mul_zero] at ht
  exact d.isUnit.mul_left_eq_zero.mp ht.symm

end CrystalFrame
end Langlands.Shimura.PEL.KottwitzPointCount
