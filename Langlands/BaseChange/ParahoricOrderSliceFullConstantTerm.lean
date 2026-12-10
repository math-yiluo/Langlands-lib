import Langlands.BaseChange.ParahoricOrderSliceObtuseConstantTerm

/-! # The constant term split by individual block orders -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet DiagonalChainCoset GeneralLinear Geometric HarmonicAnalysis
  ParabolicConstantTerm RotationCosetLeviBlocks RotationCosetTables ValuativeRel
open Classical

universe u

variable {n : ℕ} (B : BlockShape n)

/-- The nonnegative block order tuples with prescribed total order. -/
def parahoricOrderSliceOrders (v : ℤ) : Finset (Fin B.length → Fin (v.toNat + 1)) :=
  Finset.univ.filter fun d => (∑ i, ((d i).val : ℤ)) = v

@[simp]
theorem mem_parahoricOrderSliceOrders {v : ℤ} {d : Fin B.length → Fin (v.toNat + 1)} :
    d ∈ parahoricOrderSliceOrders B v ↔ (∑ i, ((d i).val : ℤ)) = v := by
  simp [parahoricOrderSliceOrders]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (B₀ C : BlockShape (m + 1))

local notation "T" => LocalFieldData.ofInstances F

private theorem parahoricOrderSliceLeviTest_split
    [MeasurableSpace (B₀.unipotentRadical F)] [BorelSpace (B₀.unipotentRadical F)]
    {π : 𝒪[F]} (hπ : Irreducible π) (a : Fˣ) (w : MinimalRepresentatives B₀ C) :
    (∏ i, ((chainSubgroup hπ C.length (restrictedJumps B₀ C w.val i)).relIndex
        (standardMaximalCompact F (B₀.size i)) : ℂ)) •
        parahoricOrderSliceLeviTest B₀ C w.val a =
      ∑ d ∈ parahoricOrderSliceOrders B₀ ((T).ord (a : F)),
        parahoricOrderSliceOrderWeight B₀ (T).residueCardinality (fun i => (d i).val) •
          parahoricOrderSliceLeviTensor B₀ C w (fun i => (d i).val) := by
  apply schwartzBruhat_ext
  intro ℓ
  simp_rw [parahoricOrderSliceBlockSubgroup B₀ C hπ w]
  let v := (T).ord (a : F)
  let orders (i : Fin B₀.length) := (T).ord (determinant (ℓ i) : F)
  let integral (i : Fin B₀.length) :=
    InOrd (blkOf (parahoricOrderSliceBlockShape B₀ C w i)) (ℓ i).val
  let c : ℂ := ∏ i, ((J0 F (blkOf (parahoricOrderSliceBlockShape B₀ C w i))).relIndex
    (standardMaximalCompact F (B₀.size i)) : ℂ)
  let weight := parahoricOrderSliceOrderWeight B₀ (T).residueCardinality
  let lift (d : Fin B₀.length → Fin (v.toNat + 1)) (i : Fin B₀.length) : ℤ := (d i).val
  let eval := HomogeneousFunctions.Renard.evalTest ℓ
  change eval (c • parahoricOrderSliceLeviTest B₀ C w.val a) =
    eval (∑ d ∈ parahoricOrderSliceOrders B₀ v, weight (lift d) •
      parahoricOrderSliceLeviTensor B₀ C w (lift d))
  simp only [map_smul, map_sum, smul_eq_mul, eval, HomogeneousFunctions.Renard.evalTest_apply]
  rw [parahoricOrderSliceLeviTest_apply B₀ C hπ, (parahoricOrderSliceLeviBlocks B₀ C w a ℓ),
    parahoricOrderSliceLeviWeight_eq_orderWeight B₀ ℓ, mul_ite, mul_zero]
  have hterm (d : Fin B₀.length → Fin (v.toNat + 1)) :
      weight (lift d) * parahoricOrderSliceLeviTensor B₀ C w (lift d) ℓ =
        if (∀ i, integral i) ∧ orders = lift d then c * weight (lift d) else 0 := by
    rw [parahoricOrderSliceLeviTensor, SchwartzBruhat.piTensor_apply]
    simp_rw [parahoricOrderSliceTest_apply_ord, ord_parahoricOrderSliceOrderUnit]
    by_cases h : (∀ i, integral i) ∧ orders = lift d
    · rw [ite_eq_left h, mul_comm c (weight (lift d))]
      congr 1
      exact Finset.prod_congr rfl fun i _ =>
        ite_eq_left (And.intro (h.1 i) (congrFun h.2 i))
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i, ¬ (integral i ∧ orders i = lift d i) := by
        by_contra hn
        push Not at hn
        exact h ⟨fun i => (hn i).1, funext fun i => (hn i).2⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
  simp_rw [hterm]
  by_cases h : (∀ i, integral i) ∧ (∑ i, orders i) = v
  · rw [ite_eq_left h]
    have hn (i) : 0 ≤ orders i := by
      have hdet := IntegralMatrixReduction.det_le_one (M := (ℓ i).val) (fun p q => (h.1 i p q).1)
      have hord := (FML.ord_nonneg_iff_mem_integer F (ℓ i).val.det).mpr
        ((Valuation.mem_integer_iff _ _).mpr hdet)
      change 0 ≤ FML.ord F (determinant (ℓ i) : F) at hord
      rw [FML.ord_of_ne_zero F (determinant (ℓ i)).ne_zero] at hord
      exact WithTop.coe_le_coe.mp hord
    have hle (i) : orders i ≤ v :=
      (Finset.single_le_sum (f := orders) (fun j _ => hn j) (Finset.mem_univ i)).trans_eq h.2
    let d (i : Fin B₀.length) : Fin (v.toNat + 1) :=
      ⟨(orders i).toNat, Nat.lt_succ_of_le (Int.toNat_le_toNat (hle i))⟩
    have hd : lift d = orders := funext fun i => Int.toNat_of_nonneg (hn i)
    have hmem : d ∈ parahoricOrderSliceOrders B₀ v := by
      apply (mem_parahoricOrderSliceOrders B₀).mpr
      change (∑ i, lift d i) = v
      rw [hd]
      exact h.2
    rw [Finset.sum_eq_single_of_mem d hmem, ite_eq_left ⟨h.1, hd.symm⟩, hd]
    intro e _ he
    exact ite_eq_right fun hp => he (funext fun i => Fin.ext
      (Int.ofNat.inj (congrFun (hp.2.symm.trans hd.symm) i)))
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun d hd => ite_eq_right fun hp => h ⟨hp.1, ?_⟩
    rw [hp.2]
    exact (mem_parahoricOrderSliceOrders B₀).mp hd

variable [MeasurableSpace (B₀.unipotentRadical F)] [BorelSpace (B₀.unipotentRadical F)]
  [MeasurableSpace (standardMaximalCompact F (m + 1))]
  [BorelSpace (standardMaximalCompact F (m + 1))]

/-- The full constant term in a compact-conjugation invariant Levi distribution,
expanded as a weighted sum of external products of block order slices. -/
def ParahoricOrderSliceFullConstantTermStatement : Prop :=
  ∀ {π : 𝒪[F]} (_hπ : Irreducible π) (a : Fˣ) (D : Distribution (B₀.Levi F)),
    (∀ l : B₀.Levi F, B₀.leviEmbedding F l ∈ standardMaximalCompact F (m + 1) →
      ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ) →
    D (normalizedParabolicConstantTerm F B₀ (parahoricOrderSliceTest C a)) =
      ∑ w : MinimalRepresentatives B₀ C, ∑ d ∈ parahoricOrderSliceOrders B₀ ((T).ord (a : F)),
        parahoricOrderSliceOrderWeight B₀ (T).residueCardinality (fun i => (d i).val) *
          D (parahoricOrderSliceLeviTensor B₀ C w (fun i => (d i).val))

theorem distribution_full_constantTerm_parahoricOrderSlice :
    ParahoricOrderSliceFullConstantTermStatement (F := F) B₀ C := by
  intro π hπ a D hD
  rw [distribution_constantTerm_parahoricOrderSlice B₀ C hπ a D hD]
  refine Finset.sum_congr rfl fun w _ => ?_
  simpa only [map_smul, map_sum, smul_eq_mul, restrictedJumps] using
    congrArg D (parahoricOrderSliceLeviTest_split B₀ C hπ a w)

end Langlands.BaseChange
