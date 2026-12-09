import Langlands.Global.SimilitudeOrderCompletion
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Tactic.Abel

/-! # Local conditions for finite adelic congruence levels -/

noncomputable section

open scoped Pointwise TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Global Set Module

section Subgroup

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private theorem orderCongruence_mul (Λ : Subring A) (N : ℕ) {a b : Aˣ}
    (ha : (a : A) - 1 ∈ (N : R) • (Λ : Set A))
    (hb : (b : A) - 1 ∈ (N : R) • (Λ : Set A)) :
    ((a * b : Aˣ) : A) - 1 ∈ (N : R) • (Λ : Set A) := by
  obtain ⟨x, hx, hx'⟩ := ha
  obtain ⟨y, hy, hy'⟩ := hb
  simp only [Algebra.smul_def, map_natCast] at hx' hy'
  have ha' : (a : A) = 1 + (N : A) * x := by rw [hx']; abel
  have hb' : (b : A) = 1 + (N : A) * y := by rw [hy']; abel
  have hxy : ((N : A) * x) * ((N : A) * y) = (N : A) * ((N : A) * (x * y)) := by
    rw [mul_assoc, ← mul_assoc x (N : A) y, (Nat.cast_commute N x).eq.symm, mul_assoc]
  refine ⟨x + y + (N : A) * (x * y),
    Λ.add_mem (Λ.add_mem hx hy) (Λ.mul_mem (natCast_mem Λ N) (Λ.mul_mem hx hy)), ?_⟩
  simp only [Algebra.smul_def, map_natCast, Units.val_mul, ha', hb', mul_add, add_mul,
    one_mul, mul_one, hxy]
  abel

/-- Similitudes whose underlying unit and its inverse are congruent to one modulo
the indicated natural-number multiple of the order. -/
def orderCongruenceSubgroup (σ : AlgebraInvolution R A) (Λ : Subring A) (N : ℕ) :
    Subgroup σ.similitudes where
  carrier := {g | (σ.underlyingUnit g : A) - 1 ∈ (N : R) • (Λ : Set A) ∧
    (σ.underlyingUnit g⁻¹ : A) - 1 ∈ (N : R) • (Λ : Set A)}
  one_mem' := by
    have h : (0 : A) ∈ (N : R) • (Λ : Set A) := ⟨0, Λ.zero_mem, smul_zero _⟩
    simpa only [Set.mem_ofPred_eq, inv_one, _root_.map_one, Units.val_one, sub_self]
      using And.intro h h
  mul_mem' {g h} hg hh := by
    change (σ.underlyingUnit _ : A) - 1 ∈ _ ∧ (σ.underlyingUnit (_ * _)⁻¹ : A) - 1 ∈ _
    rw [mul_inv_rev, _root_.map_mul, _root_.map_mul]
    exact ⟨orderCongruence_mul Λ N hg.1 hh.1, orderCongruence_mul Λ N hh.2 hg.2⟩
  inv_mem' {g} hg := by
    change (σ.underlyingUnit g⁻¹ : A) - 1 ∈ _ ∧ (σ.underlyingUnit g⁻¹⁻¹ : A) - 1 ∈ _
    rw [inv_inv]
    exact ⟨hg.2, hg.1⟩

@[simp] theorem mem_orderCongruenceSubgroup (σ : AlgebraInvolution R A) (Λ : Subring A) (N : ℕ)
    (g : σ.similitudes) :
    g ∈ σ.orderCongruenceSubgroup Λ N ↔
      (σ.underlyingUnit g : A) - 1 ∈ (N : R) • (Λ : Set A) ∧
      (σ.underlyingUnit g⁻¹ : A) - 1 ∈ (N : R) • (Λ : Set A) :=
  Iff.rfl

end Subgroup

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B

private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf

private theorem natCast_smul_set {R S A : Type*} [Semiring R] [Semiring S] [AddCommMonoid A]
    [Module R A] [Module S A] (N : ℕ) (s : Set A) : (N : R) • s = (N : S) • s := by
  ext x
  simp only [Set.mem_smul_set, Nat.cast_smul_eq_nsmul]

theorem finiteAdelicClosure_scaledLattice (Λ : Subring B) {N : ℕ} (hN : N ≠ 0) :
    finiteAdelicClosure (scaledLattice Λ N : Set B) =
      (N : Af) • (finiteAdelicOrder Λ : Set Bf) := by
  let d := TensorProduct.mk ℚ Af B (1 : Af)
  let : ContinuousSMul Af Bf := IsModuleTopology.toContinuousSMul Af Bf
  let : ContinuousConstSMul ℚ Bf :=
    ⟨fun q => by
      simpa only [IsScalarTower.algebraMap_smul] using
        (continuous_const_smul (algebraMap ℚ Af q) : Continuous ((algebraMap ℚ Af q) • · : Bf → Bf))⟩
  have hL : (scaledLattice Λ N : Set B) = (N : ℚ) • (Λ : Set B) := by
    ext x
    change (∃ y, y ∈ Λ ∧ (N : ℤ) • y = x) ↔ x ∈ (N : ℚ) • (Λ : Set B)
    simp only [Set.mem_smul_set, Nat.cast_smul_eq_nsmul]
    rfl
  have hS (s : Set Bf) : (N : ℚ) • s = (N : Af) • s := by
    exact natCast_smul_set N s
  change closure (d '' (scaledLattice Λ N : Set B)) = _
  rw [hL, Set.image_smul_comm d _ _ (d.map_smul _), closure_smul₀' (Nat.cast_ne_zero.mpr hN),
    hS]
  rfl

variable {ι : Type*} [Fintype ι] {Λ : Subring B} {b : Basis ι ℚ B}

theorem mem_scaledLatticeClosure_iff_local (h : Submodule.span ℤ (Set.range b) =
    Λ.toAddSubgroup.toIntSubmodule) {N : ℕ} (hN : N ≠ 0) (x : Bf) :
    x ∈ finiteAdelicClosure (scaledLattice Λ N : Set B) ↔ ∀ v : FinitePlace ℚ,
      changeCoefficients (finiteEvaluation v) x ∈
        (N : FiniteCompletion ℚ v) • (localCompletedOrder Λ v : Set _) := by
  rw [finiteAdelicClosure_scaledLattice Λ hN]
  have ha (s : Set Bf) : (N : Af) • s = (N : ℚ) • s := natCast_smul_set N s
  have hv (v : FinitePlace ℚ) (s : Set (FiniteCompletion ℚ v ⊗[ℚ] B)) :
      (N : FiniteCompletion ℚ v) • s = (N : ℚ) • s := natCast_smul_set N s
  simp only [ha, hv, ← preimage_smul_inv₀ (show (N : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr hN),
    Set.mem_preimage]
  change ((N : ℚ)⁻¹ • x) ∈ finiteAdelicOrder Λ ↔ ∀ v : FinitePlace ℚ,
    ((N : ℚ)⁻¹ • changeCoefficients (finiteEvaluation v) x) ∈ localCompletedOrder Λ v
  simp only [mem_finiteAdelicOrder_iff_local h, map_smul]

theorem congruencePoints_eq_orderCongruenceSubgroup (σ : AlgebraInvolution ℚ B)
    (Λ : Subring B) {N : ℕ} (hN : N ≠ 0) :
    σ.congruencePoints Λ N =
      ((σ.baseChange Af).orderCongruenceSubgroup (finiteAdelicOrder Λ) N :
        Set (σ.baseChange Af).similitudes) := by
  ext g
  change (σ.baseChange Af).similitudes at g
  let u := (σ.baseChange Af).underlyingUnit
  change
    ((u g : Bf) - 1 ∈ finiteAdelicClosure (scaledLattice Λ N : Set B) ∧
      (↑((u g)⁻¹) : Bf) - 1 ∈ finiteAdelicClosure (scaledLattice Λ N : Set B)) ↔
    ((u g : Bf) - 1 ∈ (N : Af) • (finiteAdelicOrder Λ : Set Bf) ∧
      (u g⁻¹ : Bf) - 1 ∈ (N : Af) • (finiteAdelicOrder Λ : Set Bf))
  rw [finiteAdelicClosure_scaledLattice Λ hN, _root_.map_inv u g]

theorem mem_congruencePoints_iff_local (σ : AlgebraInvolution ℚ B)
    (h : Submodule.span ℤ (Set.range b) = Λ.toAddSubgroup.toIntSubmodule)
    {N : ℕ} (hN : N ≠ 0) (g : σ.FiniteAdelicPoints) :
    g ∈ σ.congruencePoints Λ N ↔ ∀ v : FinitePlace ℚ,
      σ.finiteLocalMap v g ∈ (σ.baseChange (FiniteCompletion ℚ v)).orderCongruenceSubgroup
        (localCompletedOrder Λ v) N := by
  simp only [congruencePoints, Set.mem_ofPred_eq, mem_scaledLatticeClosure_iff_local h hN,
    ← forall_and, map_sub, _root_.map_one]
  rfl

end Langlands.Shimura.AlgebraInvolution
