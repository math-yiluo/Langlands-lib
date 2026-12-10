import Langlands.BaseChange.CompactJacquetObtuseCutoff
import Langlands.BaseChange.ParahoricOrderSliceConstantTerm
import Langlands.BaseChange.ParahoricOrderSliceLeviBlocks
import Langlands.BaseChange.ParahoricOrderSliceLeviWeight
import Langlands.HarmonicAnalysis.RenardHomogeneousAveragingProof
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition
import Langlands.LocalField.IntegralMatrixReduction

/-! # The obtuse part of the order-slice constant term -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet DiagonalChainCoset GeneralLinear Geometric HarmonicAnalysis
  ParabolicConstantTerm RotationCosetLeviBlocks RotationCosetTables ValuativeRel
open Classical

universe u

variable {n : ℕ} (B : BlockShape n)

/-- The nonnegative block orders with prescribed total order in the obtuse chamber. -/
def parahoricOrderSliceObtuseOrders (v : ℤ) : Finset (Fin B.length → Fin (v.toNat + 1)) :=
  Finset.univ.filter fun d =>
    (∑ i, ((d i).val : ℤ)) = v ∧ (fun i => ((d i).val : ℤ)) ∈ compactJacquetObtuseOrders B

@[simp]
theorem mem_parahoricOrderSliceObtuseOrders {v : ℤ} {d : Fin B.length → Fin (v.toNat + 1)} :
    d ∈ parahoricOrderSliceObtuseOrders B v ↔
      (∑ i, ((d i).val : ℤ)) = v ∧ (fun i => ((d i).val : ℤ)) ∈ compactJacquetObtuseOrders B := by
  simp [parahoricOrderSliceObtuseOrders]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "T" => LocalFieldData.ofInstances F

/-- A determinant representative for the prescribed discrete order. -/
def parahoricOrderSliceOrderUnit (d : ℤ) : Fˣ :=
  Units.mk0 (T).uniformizer (fun h => by
    have hπ := (T).ord_uniformizer
    rw [h, (T).ord_zero] at hπ
    exact zero_ne_one hπ) ^ d

@[simp]
theorem ord_parahoricOrderSliceOrderUnit (d : ℤ) :
    (T).ord (parahoricOrderSliceOrderUnit (F := F) d : F) = d := by
  rw [parahoricOrderSliceOrderUnit, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    (T).ord_zpow, (T).ord_uniformizer, mul_one]

private theorem order_eq_iff_valuation_eq (x y : Fˣ) :
    (T).ord (x : F) = (T).ord (y : F) ↔ valuation F (x : F) = valuation F (y : F) := by
  calc
    _ ↔ FML.ord F (x : F) = FML.ord F (y : F) := by
      rw [FML.ord_of_ne_zero F x.ne_zero, FML.ord_of_ne_zero F y.ne_zero, WithTop.coe_inj]
      rfl
    _ ↔ _ := by
      simp only [le_antisymm_iff, FML.ord_le_ord_iff, Valuation.vle_iff_le (valuation F)]
      exact and_comm

/-- The index-normalized test in additive determinant orders. -/
theorem parahoricOrderSliceTest_apply_ord (a : Fˣ) (g : GeneralLinear n F) :
    parahoricOrderSliceTest B a g =
      if InOrd (blkOf B) g.val ∧ (T).ord (determinant g : F) = (T).ord (a : F) then
        ((J0 F (blkOf B)).relIndex (standardMaximalCompact F n) : ℂ) else 0 := by
  have h : valuation F g.val.det = valuation F (a : F) ↔
      (T).ord (determinant g : F) = (T).ord (a : F) :=
    (order_eq_iff_valuation_eq (determinant g) a).symm
  simp only [parahoricOrderSliceTest_apply, h]

private theorem determinant_order_nonneg {r : ℕ} (b : Fin r → ℕ) {g : GeneralLinear r F}
    (h : InOrd b g.val) : 0 ≤ (T).ord (determinant g : F) := by
  have hdet := IntegralMatrixReduction.det_le_one (M := g.val) (fun i j => (h i j).1)
  have hord := (FML.ord_nonneg_iff_mem_integer F g.val.det).mpr
    ((Valuation.mem_integer_iff _ _).mpr hdet)
  change 0 ≤ FML.ord F (determinant g : F) at hord
  rw [FML.ord_of_ne_zero F (determinant g).ne_zero] at hord
  exact WithTop.coe_le_coe.mp hord

variable {m : ℕ} (B₀ C : BlockShape (m + 1))

/-- The external product of the index-normalized slices for the restricted block shapes. -/
def parahoricOrderSliceLeviTensor (w : MinimalRepresentatives B₀ C)
    (d : Fin B₀.length → ℤ) : SchwartzBruhat (B₀.Levi F) :=
  SchwartzBruhat.piTensor fun i =>
    parahoricOrderSliceTest (parahoricOrderSliceBlockShape B₀ C w i) (parahoricOrderSliceOrderUnit (d i))

private theorem parahoricOrderSliceLeviTensor_apply (w : MinimalRepresentatives B₀ C)
    (d : Fin B₀.length → ℤ) (ℓ : B₀.Levi F) :
    parahoricOrderSliceLeviTensor B₀ C w d ℓ =
      if (∀ i, InOrd (blkOf (parahoricOrderSliceBlockShape B₀ C w i)) (ℓ i).val) ∧
          (fun i => (T).ord (determinant (ℓ i) : F)) = d then
        ∏ i, ((J0 F (blkOf (parahoricOrderSliceBlockShape B₀ C w i))).relIndex
          (standardMaximalCompact F (B₀.size i)) : ℂ) else 0 := by
  rw [parahoricOrderSliceLeviTensor, SchwartzBruhat.piTensor_apply]
  simp_rw [parahoricOrderSliceTest_apply_ord, ord_parahoricOrderSliceOrderUnit]
  have hiff : (∀ i, InOrd (blkOf (parahoricOrderSliceBlockShape B₀ C w i)) (ℓ i).val ∧
      (T).ord (determinant (ℓ i) : F) = d i) ↔
      (∀ i, InOrd (blkOf (parahoricOrderSliceBlockShape B₀ C w i)) (ℓ i).val) ∧
        (fun i => (T).ord (determinant (ℓ i) : F)) = d :=
    ⟨fun h => ⟨fun i => (h i).1, funext fun i => (h i).2⟩,
      fun h i => ⟨h.1 i, congrFun h.2 i⟩⟩
  by_cases h : ∀ i, InOrd (blkOf (parahoricOrderSliceBlockShape B₀ C w i)) (ℓ i).val ∧
      (T).ord (determinant (ℓ i) : F) = d i
  · rw [ite_eq_left (hiff.mp h)]
    exact Finset.prod_congr rfl fun i _ => ite_eq_left (h i)
  · rw [ite_eq_right (mt hiff.mpr h)]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

variable [MeasurableSpace (B₀.unipotentRadical F)] [BorelSpace (B₀.unipotentRadical F)]

local notation "cut" => SchwartzBruhat.cutoff (isClopen_compactJacquetObtuseSet (F := F) B₀)

/-- A minimal-representative summand splits into block tests indexed by the
nonnegative orders of the separate blocks in the obtuse chamber. -/
theorem parahoricOrderSliceLeviTest_cutoff {π : 𝒪[F]} (hπ : Irreducible π)
    (a : Fˣ) (w : MinimalRepresentatives B₀ C) :
    (∏ i, ((chainSubgroup hπ C.length (restrictedJumps B₀ C w.val i)).relIndex
        (standardMaximalCompact F (B₀.size i)) : ℂ)) •
        cut (parahoricOrderSliceLeviTest B₀ C w.val a) =
      ∑ d ∈ parahoricOrderSliceObtuseOrders B₀ ((T).ord (a : F)),
        parahoricOrderSliceOrderWeight B₀ (T).residueCardinality (fun i => (d i).val) •
          parahoricOrderSliceLeviTensor B₀ C w (fun i => (d i).val) := by
  apply schwartzBruhat_ext
  intro ℓ
  simp_rw [parahoricOrderSliceBlockSubgroup B₀ C hπ w]
  let v := (T).ord (a : F)
  let orders (i : Fin B₀.length) := (T).ord (determinant (ℓ i) : F)
  let integral : Prop := ∀ i, InOrd (blkOf (parahoricOrderSliceBlockShape B₀ C w i)) (ℓ i).val
  let c : ℂ := ∏ i, ((J0 F (blkOf (parahoricOrderSliceBlockShape B₀ C w i))).relIndex
    (standardMaximalCompact F (B₀.size i)) : ℂ)
  let weight := parahoricOrderSliceOrderWeight B₀ (T).residueCardinality
  let lift (d : Fin B₀.length → Fin (v.toNat + 1)) (i : Fin B₀.length) : ℤ := (d i).val
  let eval := HomogeneousFunctions.Renard.evalTest ℓ
  change eval (c • cut (parahoricOrderSliceLeviTest B₀ C w.val a)) =
    eval (∑ d ∈ parahoricOrderSliceObtuseOrders B₀ v, weight (lift d) •
      parahoricOrderSliceLeviTensor B₀ C w (lift d))
  simp only [map_smul, map_sum, smul_eq_mul, eval, HomogeneousFunctions.Renard.evalTest_apply]
  have hcut : ℓ ∈ compactJacquetObtuseSet B₀ ↔ orders ∈ compactJacquetObtuseOrders B₀ := Iff.rfl
  have hs := parahoricOrderSliceLeviBlocks (F := F) B₀ C w a ℓ
  change _ ↔ integral ∧ ∑ i, orders i = v at hs
  have hleft : c * cut (parahoricOrderSliceLeviTest B₀ C w.val a) ℓ =
      if integral ∧ (∑ i, orders i) = v ∧ orders ∈ compactJacquetObtuseOrders B₀
      then c * weight orders else 0 := by
    change c * (compactJacquetObtuseSet B₀).indicator
      (parahoricOrderSliceLeviTest B₀ C w.val a) ℓ = _
    by_cases h : ℓ ∈ compactJacquetObtuseSet B₀
    · rw [Set.indicator_of_mem h, parahoricOrderSliceLeviTest_apply B₀ C hπ]
      simp only [hs, parahoricOrderSliceLeviWeight_eq_orderWeight B₀ ℓ]
      change c * (if integral ∧ (∑ i, orders i) = v then weight orders else 0) = _
      simp only [hcut.mp h, and_true, mul_ite, mul_zero]
    · rw [Set.indicator_of_notMem h, mul_zero, ite_eq_right (fun hp => h (hcut.mpr hp.2.2))]
  rw [hleft]
  have hright (d : Fin B₀.length → Fin (v.toNat + 1)) :
      weight (lift d) * parahoricOrderSliceLeviTensor B₀ C w (lift d) ℓ =
        if integral ∧ orders = lift d then c * weight (lift d) else 0 := by
    rw [parahoricOrderSliceLeviTensor_apply]
    change weight (lift d) * (if integral ∧ orders = lift d then c else 0) = _
    split_ifs
    · exact mul_comm _ _
    · exact mul_zero _
  simp_rw [hright]
  by_cases h : integral ∧ (∑ i, orders i) = v ∧ orders ∈ compactJacquetObtuseOrders B₀
  · rw [ite_eq_left h]
    have hnonneg (i) : 0 ≤ orders i := determinant_order_nonneg _ (g := ℓ i) (h.1 i)
    have hle (i) : orders i ≤ v :=
      (Finset.single_le_sum (f := orders) (fun j _ => hnonneg j) (Finset.mem_univ i)).trans_eq h.2.1
    let d (i : Fin B₀.length) : Fin (v.toNat + 1) :=
      ⟨(orders i).toNat, Nat.lt_succ_of_le (Int.toNat_le_toNat (hle i))⟩
    have hd : lift d = orders := funext fun i => Int.toNat_of_nonneg (hnonneg i)
    have hmem : d ∈ parahoricOrderSliceObtuseOrders B₀ v := by
      apply (mem_parahoricOrderSliceObtuseOrders B₀).mpr
      change (∑ i, lift d i) = v ∧ lift d ∈ compactJacquetObtuseOrders B₀
      rw [hd]
      exact h.2
    rw [Finset.sum_eq_single_of_mem d hmem, ite_eq_left ⟨h.1, hd.symm⟩, hd]
    intro e _ he
    refine ite_eq_right fun hp => he (funext fun i => Fin.ext ?_)
    exact Int.ofNat.inj (congrFun (hp.2.symm.trans hd.symm) i)
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    have horders := (mem_parahoricOrderSliceObtuseOrders B₀).mp hd
    change (∑ i, lift d i) = v ∧ lift d ∈ compactJacquetObtuseOrders B₀ at horders
    apply ite_eq_right
    intro hp
    exact h ⟨hp.1, by simpa only [hp.2] using horders⟩

variable [MeasurableSpace (standardMaximalCompact F (m + 1))]
  [BorelSpace (standardMaximalCompact F (m + 1))]

/-- The normalized constant term with obtuse cutoff in a Levi distribution,
expanded as a sum of evaluations on external products of block order slices. -/
def ParahoricOrderSliceObtuseConstantTermStatement : Prop :=
  ∀ {π : 𝒪[F]} (_hπ : Irreducible π) (a : Fˣ) (D : Distribution (B₀.Levi F)),
    (∀ l : B₀.Levi F, B₀.leviEmbedding F l ∈ standardMaximalCompact F (m + 1) →
      ∀ ψ, D (cut (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ)) =
        D (cut ψ)) →
    D (cut (normalizedParabolicConstantTerm F B₀ (parahoricOrderSliceTest C a))) =
      ∑ w : MinimalRepresentatives B₀ C, ∑ d ∈ parahoricOrderSliceObtuseOrders B₀ ((T).ord (a : F)),
        parahoricOrderSliceOrderWeight B₀ (T).residueCardinality (fun i => (d i).val) *
          D (parahoricOrderSliceLeviTensor B₀ C w (fun i => (d i).val))

theorem distribution_obtuse_constantTerm_parahoricOrderSlice :
    ParahoricOrderSliceObtuseConstantTermStatement (F := F) B₀ C := by
  intro π hπ a D hD
  change (D.comp cut) (normalizedParabolicConstantTerm F B₀ (parahoricOrderSliceTest C a)) = _
  rw [distribution_constantTerm_parahoricOrderSlice B₀ C hπ a (D.comp cut) hD]
  refine Finset.sum_congr rfl fun w _ => ?_
  simpa only [map_smul, map_sum, smul_eq_mul, LinearMap.comp_apply, restrictedJumps] using
    congrArg D (parahoricOrderSliceLeviTest_cutoff B₀ C hπ a w)

end Langlands.BaseChange
