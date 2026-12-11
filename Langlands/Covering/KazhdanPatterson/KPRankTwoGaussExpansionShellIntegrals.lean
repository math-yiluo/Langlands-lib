import Langlands.Covering.KazhdanPatterson.KPTameShellIntegrals
import Langlands.Covering.KazhdanPatterson.KPRankOneResidueLimit

/-! # Shell decompositions of the rank-two Jacquet integrals over a nonarchimedean local field -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Shells

theorem ord_add_eq_of_lt {k : ℤ} {y w : F} (hy : y ∈ ordShell k)
    (hw : ((k + 1 : ℤ) : WithTop ℤ) ≤ FML.ord F w) : y + w ∈ ordShell k := by
  have hy' : FML.ord F y = ((k : ℤ) : WithTop ℤ) := hy
  have hlt : FML.ord F y < FML.ord F w := by
    rw [hy']
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hw
  change FML.ord F (y + w) = _
  rw [(FML.ord F).map_add_eq_of_lt_left hlt, hy']

theorem add_mem_ordShell_iff {k : ℤ} {y w : F}
    (hw : ((k + 1 : ℤ) : WithTop ℤ) ≤ FML.ord F w) : y + w ∈ ordShell k ↔ y ∈ ordShell k := by
  constructor
  · intro h
    have hw' : ((k + 1 : ℤ) : WithTop ℤ) ≤ FML.ord F (-w) := by rwa [FML.ord_neg]
    simpa using ord_add_eq_of_lt h hw'
  · exact fun h => ord_add_eq_of_lt h hw

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- A shell integral of a function that is multiplied by a constant different from one under a
translation preserving the shell vanishes. -/
theorem setIntegral_ordShell_eq_zero_of_translate {k : ℤ} (f : F → ℂ) {w : F}
    (hw : ((k + 1 : ℤ) : WithTop ℤ) ≤ FML.ord F w) {z : ℂ} (hz : z ≠ 1)
    (hf : ∀ y ∈ ordShell k, f (y + w) = z * f y) :
    ∫ y in ordShell k, f y ∂μ = 0 := by
  set S : Set F := ordShell k
  have hS : MeasurableSet S := measurableSet_ordShell k
  have h1 : ∫ y, S.indicator f (y + w) ∂μ = ∫ y, S.indicator f y ∂μ :=
    integral_add_right_eq_self _ w
  have h2 : (fun y => S.indicator f (y + w)) = fun y => z * S.indicator f y := by
    funext y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem ((add_mem_ordShell_iff hw).mpr hy), Set.indicator_of_mem hy,
        hf y hy]
    · rw [Set.indicator_of_notMem (fun h => hy ((add_mem_ordShell_iff hw).mp h)),
        Set.indicator_of_notMem hy, mul_zero]
  rw [h2, integral_const_mul, integral_indicator hS] at h1
  have h3 : (z - 1) * ∫ y in S, f y ∂μ = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hz)

variable (ψ : AddChar F ℂ) (hψ0 : ∀ z ∈ FML.lattice F 0, ψ z = 1)

/-- Shells of large order against `ψ(-X y)` vanish: for `ord X + k ≤ -2` and a function invariant
on the shell under translation by the lattice of order `k + 1`. -/
theorem setIntegral_ordShell_addChar_eq_zero {y₀ : F}
    (hy₀ : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y₀) (hψy₀ : ψ y₀ ≠ 1) {X : F} (hX : X ≠ 0)
    {k l : ℤ} (hl : FML.ord F X = ((l : ℤ) : WithTop ℤ)) (hk : l + k ≤ -2) (Φ : F → ℂ)
    (hΦ : ∀ y ∈ ordShell k, ∀ w : F, ((k + 1 : ℤ) : WithTop ℤ) ≤ FML.ord F w →
      Φ (y + w) = Φ y) :
    ∫ y in ordShell k, ψ (-(X * y)) * Φ y ∂μ = 0 := by
  obtain ⟨w, hwdef⟩ : ∃ w : F, w = -(y₀ / X) := ⟨_, rfl⟩
  have hwX : -(X * w) = y₀ := by
    rw [hwdef, mul_neg, neg_neg]
    field_simp
  have hw : ((k + 1 : ℤ) : WithTop ℤ) ≤ FML.ord F w := by
    have hy₀0 : y₀ ≠ 0 := by
      rintro rfl
      exact hψy₀ (AddChar.map_zero_eq_one ψ)
    obtain ⟨m, hm⟩ : ∃ m : ℤ, FML.ord F y₀ = ((m : ℤ) : WithTop ℤ) := by
      have hne : FML.ord F y₀ ≠ ⊤ := (FML.ord_ne_top_iff F).mpr hy₀0
      exact WithTop.ne_top_iff_exists.mp hne |>.imp fun a ha => ha.symm
    have hm1 : -1 ≤ m := by rw [hm] at hy₀; exact WithTop.coe_le_coe.mp hy₀
    have hw0 : w ≠ 0 := by
      rw [hwdef, neg_ne_zero]
      exact div_ne_zero hy₀0 hX
    obtain ⟨a, ha⟩ : ∃ a : ℤ, FML.ord F w = ((a : ℤ) : WithTop ℤ) := by
      have hne : FML.ord F w ≠ ⊤ := (FML.ord_ne_top_iff F).mpr hw0
      exact WithTop.ne_top_iff_exists.mp hne |>.imp fun a ha => ha.symm
    have hmul : X * w = -y₀ := by rw [← hwX, neg_neg]
    have h := congrArg (FML.ord F) hmul
    rw [FML.ord_mul, FML.ord_neg, hl, ha, hm, ← WithTop.coe_add, WithTop.coe_eq_coe] at h
    have hord : FML.ord F w = ((m - l : ℤ) : WithTop ℤ) := by
      rw [ha]; congr 1; omega
    rw [hord]
    exact WithTop.coe_le_coe.mpr (by omega)
  refine setIntegral_ordShell_eq_zero_of_translate μ _ hw (z := ψ y₀) hψy₀ fun y hy => ?_
  rw [hΦ y hy w hw, mul_add, neg_add, AddChar.map_add_eq_mul, hwX]
  ring

end Shells

section Decomposition

/-- The lattice of order `l` followed by the shells of orders `l - 1, l - 2, …`. -/
def piece (l : ℤ) : ℕ → Set F
  | 0 => (FML.lattice F l : Set F)
  | m + 1 => ordShell (l - 1 - m)

theorem iUnion_piece (l : ℤ) : (⋃ m, piece (F := F) l m) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx : ((l : ℤ) : WithTop ℤ) ≤ FML.ord F x
  · exact ⟨0, (FML.mem_lattice F).mpr hx⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (by simp)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, FML.ord F x = ((k : ℤ) : WithTop ℤ) := by
      have hne : FML.ord F x ≠ ⊤ := (FML.ord_ne_top_iff F).mpr hx0
      exact WithTop.ne_top_iff_exists.mp hne |>.imp fun a ha => ha.symm
    have hkl : k < l := by
      rw [hk] at hx
      exact lt_of_not_ge fun h => hx (WithTop.coe_le_coe.mpr h)
    refine ⟨(l - 1 - k).toNat + 1, ?_⟩
    change FML.ord F x = _
    rw [hk]
    congr 1
    omega

theorem pairwise_disjoint_piece (l : ℤ) : Pairwise (Function.onFun Disjoint (piece (F := F) l)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hi hj => hij ?_
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · have h1 : ((l : ℤ) : WithTop ℤ) ≤ FML.ord F x := (FML.mem_lattice F).mp hi
    have h2 : FML.ord F x = ((l - 1 - j : ℤ) : WithTop ℤ) := hj
    rw [h2] at h1
    exact absurd (WithTop.coe_le_coe.mp h1) (by omega)
  · have h1 : ((l : ℤ) : WithTop ℤ) ≤ FML.ord F x := (FML.mem_lattice F).mp hj
    have h2 : FML.ord F x = ((l - 1 - i : ℤ) : WithTop ℤ) := hi
    rw [h2] at h1
    exact absurd (WithTop.coe_le_coe.mp h1) (by omega)
  · have h1 : FML.ord F x = ((l - 1 - i : ℤ) : WithTop ℤ) := hi
    have h2 : FML.ord F x = ((l - 1 - j : ℤ) : WithTop ℤ) := hj
    rw [h1] at h2
    have := WithTop.coe_eq_coe.mp h2
    congr 1
    omega

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

theorem measurableSet_piece (l : ℤ) (m : ℕ) : MeasurableSet (piece (F := F) l m) := by
  rcases m with _ | m
  · exact (isClosed_lattice l).measurableSet
  · exact measurableSet_ordShell _

omit [μ.IsAddHaarMeasure] in
/-- An integral over the local field as the integral over a lattice plus the shell integrals
outside it, under absolute summability of the shell integrals. -/
theorem integrable_and_integral_eq_lattice_add_tsum (f : F → ℂ) (l : ℤ)
    (hf0 : IntegrableOn f (FML.lattice F l : Set F) μ)
    (hfk : ∀ m : ℕ, IntegrableOn f (ordShell (l - 1 - m)) μ)
    (hsum : Summable fun m : ℕ => ∫ x in ordShell (l - 1 - m), ‖f x‖ ∂μ) :
    Integrable f μ ∧ ∫ x, f x ∂μ = ∫ x in (FML.lattice F l : Set F), f x ∂μ +
      ∑' m : ℕ, ∫ x in ordShell (l - 1 - m), f x ∂μ := by
  have hi : ∀ m, IntegrableOn f (piece l m) μ := by
    intro m
    rcases m with _ | m
    · exact hf0
    · exact hfk m
  have hs : Summable fun m : ℕ => ∫ x in piece l m, ‖f x‖ ∂μ :=
    (summable_nat_add_iff 1).mp hsum
  have hU := integrableOn_iUnion_of_summable_integral_norm hi hs
  rw [iUnion_piece, integrableOn_univ] at hU
  refine ⟨hU, ?_⟩
  have h := integral_iUnion (μ := μ) (f := f) (measurableSet_piece (F := F) l)
    (pairwise_disjoint_piece (F := F) l)
    (by rw [iUnion_piece, integrableOn_univ]; exact hU)
  rw [iUnion_piece, setIntegral_univ] at h
  rw [h]
  have hsI : Summable fun m : ℕ => ∫ x in piece l m, f x ∂μ := by
    refine Summable.of_norm_bounded hs fun m => ?_
    exact norm_integral_le_integral_norm _
  rw [hsI.tsum_eq_zero_add]
  rfl

end Decomposition

section Evaluation

open scoped _root_.Topology

/-- A function invariant under translation by a lattice is continuous. -/
theorem continuous_of_add_lattice {f : F → ℂ} (j : ℤ)
    (hf : ∀ x, ∀ w ∈ FML.lattice F j, f (x + w) = f x) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hnhds : {y : F | y - x ∈ FML.lattice F j} ∈ 𝓝 x := by
    refine IsOpen.mem_nhds ((isOpen_lattice j).preimage (continuous_id.sub continuous_const)) ?_
    simp only [Set.mem_ofPred_eq, sub_self]
    exact zero_mem _
  refine (continuousAt_const (y := f x)).congr (Filter.mem_of_superset hnhds fun y hy => ?_)
  have h := hf x (y - x) hy
  rw [add_sub_cancel] at h
  exact h.symm

/-- A function that is constant on the lattice of order `l` and, on each shell of order `k < l`,
invariant under translation by the lattice of order `k + 1`, is continuous. -/
theorem continuous_of_shells {Φ : F → ℂ} {l : ℤ} {c₀ : ℂ}
    (hΦ0 : ∀ x ∈ FML.lattice F l, Φ x = c₀)
    (hΦk : ∀ k < l, ∀ x ∈ ordShell k, ∀ w ∈ FML.lattice F (k + 1), Φ (x + w) = Φ x) :
    Continuous Φ := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ FML.lattice F l
  · refine (continuousAt_const (y := Φ x)).congr (Filter.mem_of_superset
      ((isOpen_lattice l).mem_nhds hx) fun y hy => ?_)
    change Φ x = Φ y
    rw [hΦ0 x hx, hΦ0 y hy]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (zero_mem _)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, FML.ord F x = ((k : ℤ) : WithTop ℤ) := by
      have hne : FML.ord F x ≠ ⊤ := (FML.ord_ne_top_iff F).mpr hx0
      exact WithTop.ne_top_iff_exists.mp hne |>.imp fun a ha => ha.symm
    have hkl : k < l := by
      rw [FML.mem_lattice, hk] at hx
      exact lt_of_not_ge fun h => hx (WithTop.coe_le_coe.mpr h)
    have hnhds : {y : F | y - x ∈ FML.lattice F (k + 1)} ∈ 𝓝 x := by
      refine IsOpen.mem_nhds ((isOpen_lattice (k + 1)).preimage
        (continuous_id.sub continuous_const)) ?_
      simp only [Set.mem_ofPred_eq, sub_self]
      exact zero_mem _
    refine (continuousAt_const (y := Φ x)).congr (Filter.mem_of_superset hnhds fun y hy => ?_)
    have h := hΦk k hkl x hk (y - x) hy
    rw [add_sub_cancel] at h
    exact h.symm

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- **Evaluation of a local Jacquet-type integral by shells.** Let `ψ` be a unitary additive
character trivial on the integers and nontrivial on the lattice of order `-1`, and let `Φ` be
constant equal to `c₀` on the lattice of order `l` and, on each shell of order `k < l`, invariant
under translation by the lattice of order `k + 1`. If the shell integrals of `‖Φ‖` are summable,
then `ψ(-x) Φ(x)` is integrable, and its integral is `c₀` times the volume of the lattice of order
`l` (when `l ≥ 0`) plus the integrals over the shells of orders `-1, …, l - 1`. -/
theorem integrable_and_integral_eq_of_shells (ψ : AddChar F ℂ) (hψn : ∀ x, ‖ψ x‖ = 1)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ z = 1) {y₀ : F}
    (hy₀ : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y₀) (hψy₀ : ψ y₀ ≠ 1)
    (Φ : F → ℂ) (l : ℤ) (c₀ : ℂ) (hΦ0 : ∀ x ∈ FML.lattice F l, Φ x = c₀)
    (hΦk : ∀ k < l, ∀ x ∈ ordShell k, ∀ w ∈ FML.lattice F (k + 1), Φ (x + w) = Φ x)
    (hsum : Summable fun m : ℕ => ∫ x in ordShell (l - 1 - m), ‖Φ x‖ ∂μ) :
    Integrable (fun x => ψ (-x) * Φ x) μ ∧
      ∫ x, ψ (-x) * Φ x ∂μ = (if 0 ≤ l then c₀ * μ.real (FML.lattice F l : Set F) else 0) +
        ∑ m ∈ Finset.range (l + 1).toNat, ∫ x in ordShell (l - 1 - m), ψ (-x) * Φ x ∂μ := by
  classical
  have hψc : Continuous fun x : F => ψ (-x) := by
    refine (continuous_of_add_lattice (f := ψ) 0 fun x w hw => ?_).comp continuous_neg
    rw [AddChar.map_add_eq_mul, hψ0 w hw, mul_one]
  have hΦc : Continuous Φ := continuous_of_shells hΦ0 hΦk
  have hfc : Continuous fun x => ψ (-x) * Φ x := hψc.mul hΦc
  have hnorm : ∀ x, ‖ψ (-x) * Φ x‖ = ‖Φ x‖ := fun x => by rw [norm_mul, hψn, one_mul]
  have hdec := integrable_and_integral_eq_lattice_add_tsum μ (fun x => ψ (-x) * Φ x) l
    (hfc.continuousOn.integrableOn_compact (isCompact_lattice l))
    (fun m => hfc.continuousOn.integrableOn_compact (isCompact_ordShell _))
    (by simpa only [hnorm] using hsum)
  refine ⟨hdec.1, ?_⟩
  rw [hdec.2]
  congr 1
  · have hlat : ∫ x in (FML.lattice F l : Set F), ψ (-x) * Φ x ∂μ =
        c₀ * ∫ x in (FML.lattice F l : Set F), ψ (-x) ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (isClosed_lattice l).measurableSet fun x hx => ?_
      rw [hΦ0 x hx, mul_comm]
    rw [hlat]
    split_ifs with hl
    · have h1 : ∫ x in (FML.lattice F l : Set F), ψ (-x) ∂μ =
          ∫ x in (FML.lattice F l : Set F), (1 : ℂ) ∂μ := by
        refine setIntegral_congr_fun (isClosed_lattice l).measurableSet fun x hx => ?_
        refine hψ0 _ ?_
        have hx' : ((l : ℤ) : WithTop ℤ) ≤ FML.ord F (-x) := by
          rw [FML.ord_neg]; exact hx
        exact le_trans (WithTop.coe_le_coe.mpr hl) hx'
      rw [h1, setIntegral_const, Complex.real_smul, mul_one, mul_comm]
    · let χ : AddChar F ℂ :=
        { toFun := fun x => ψ (-x)
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun a b => by rw [neg_add, AddChar.map_add_eq_mul] }
      have hmem : -y₀ ∈ (FML.lattice F l).toAddSubgroup := by
        change ((l : ℤ) : WithTop ℤ) ≤ FML.ord F (-y₀)
        rw [FML.ord_neg]
        exact le_trans (WithTop.coe_le_coe.mpr (by omega)) hy₀
      have h0 := setIntegral_addChar_eq_zero μ (FML.lattice F l).toAddSubgroup
        (isClosed_lattice l).measurableSet χ hmem (by
          change ψ (-(-y₀)) ≠ 1
          rw [neg_neg]
          exact hψy₀)
      change c₀ * ∫ x in ((FML.lattice F l).toAddSubgroup : Set F), χ x ∂μ = 0
      rw [h0, mul_zero]
  · refine tsum_eq_sum fun m hm => ?_
    rw [Finset.mem_range, not_lt] at hm
    have hk : (0 : ℤ) + (l - 1 - m) ≤ -2 := by omega
    have h := setIntegral_ordShell_addChar_eq_zero μ ψ hy₀ hψy₀ (X := 1) one_ne_zero
      (l := 0) (by simp) hk Φ (fun y hy w hw => hΦk _ (by omega) y hy w hw)
    simpa only [one_mul] using h

/-- The pieces of a shell decomposition: the lattice term at `k = 0` and the shell integrals over
the shells of order `l - k` for `k ≥ 1`. -/
def shellPiece (f : F → ℂ) (c₀ : ℂ) (l k : ℤ) : ℂ :=
  if k = 0 then (if 0 ≤ l then c₀ * μ.real (FML.lattice F l : Set F) else 0)
  else if 0 < k then ∫ x in ordShell (l - k), f x ∂μ else 0

/-- The shell evaluation as a sum over all pieces. -/
theorem integral_eq_tsum_shellPiece (ψ : AddChar F ℂ) (hψn : ∀ x, ‖ψ x‖ = 1)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ z = 1) {y₀ : F}
    (hy₀ : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y₀) (hψy₀ : ψ y₀ ≠ 1)
    (Φ : F → ℂ) (l : ℤ) (c₀ : ℂ) (hΦ0 : ∀ x ∈ FML.lattice F l, Φ x = c₀)
    (hΦk : ∀ k < l, ∀ x ∈ ordShell k, ∀ w ∈ FML.lattice F (k + 1), Φ (x + w) = Φ x)
    (hsum : Summable fun m : ℕ => ∫ x in ordShell (l - 1 - m), ‖Φ x‖ ∂μ) :
    ∫ x, ψ (-x) * Φ x ∂μ = ∑' k : ℤ, shellPiece μ (fun x => ψ (-x) * Φ x) c₀ l k := by
  classical
  rw [(integrable_and_integral_eq_of_shells μ ψ hψn hψ0 hy₀ hψy₀ Φ l c₀ hΦ0 hΦk hsum).2]
  set T : Finset ℤ := insert 0 (Finset.Icc 1 (l + 1))
  have hzero : ∀ k ∉ T, shellPiece μ (fun x => ψ (-x) * Φ x) c₀ l k = 0 := by
    intro k hk
    simp only [T, Finset.mem_insert, Finset.mem_Icc, not_or, not_and_or, not_le] at hk
    unfold shellPiece
    rw [ite_eq_right hk.1]
    split_ifs with hpos
    · have hk2 : (0 : ℤ) + (l - k) ≤ -2 := by omega
      have h := setIntegral_ordShell_addChar_eq_zero μ ψ hy₀ hψy₀ (X := 1) one_ne_zero
        (l := 0) (by simp) hk2 Φ (fun y hy w hw => hΦk _ (by omega) y hy w hw)
      simpa only [one_mul] using h
    · rfl
  rw [tsum_eq_sum hzero, Finset.sum_insert (by simp)]
  refine congrArg₂ (· + ·) (by simp [shellPiece]) ?_
  · have himg : Finset.Icc (1 : ℤ) (l + 1) =
        (Finset.range (l + 1).toNat).image (fun m : ℕ => (m : ℤ) + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(k - 1).toNat, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩
        omega
    rw [himg, Finset.sum_image (fun a _ b _ h => by exact_mod_cast (add_right_cancel h))]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold shellPiece
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 2
    ring_nf

end Evaluation

section Volume

/-- The lattice of order `a` is the preimage of the lattice of order `b` under multiplication by
`ϖ ^ (b - a)`. -/
theorem lattice_eq_preimage (a b : ℤ) :
    (FML.lattice F a : Set F) =
      (fun x => LocalField.uniformizer F ^ (b - a) * x) ⁻¹' (FML.lattice F b : Set F) := by
  ext x
  simp only [Set.mem_preimage, SetLike.mem_coe, FML.mem_lattice, FML.ord_mul, ord_uniformizer_zpow]
  generalize FML.ord F x = o
  induction o using WithTop.recTopCoe with
  | top => simp
  | coe m =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
    omega

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- Volumes of lattices: `vol(𝔭^a) = q^(b - a) vol(𝔭^b)`. -/
theorem measureReal_lattice (a b : ℤ) :
    μ.real (FML.lattice F a : Set F) =
      (LocalField.residueCardinality F : ℝ) ^ (b - a) * μ.real (FML.lattice F b : Set F) := by
  have hc : LocalField.uniformizer F ^ (b - a) ≠ 0 :=
    zpow_ne_zero _ (LocalField.uniformizer_ne_zero F)
  have habs : LocalField.residueNormalizedAbsoluteValue F (LocalField.uniformizer F ^ (b - a)) =
      (LocalField.residueCardinality F : ℝ) ^ (-(b - a)) :=
    LocalField.residueNormalizedAbsoluteValue_of_ord_eq F (ord_uniformizer_zpow (b - a))
  have h := measure_preimage_mul_left_residueAbs μ _ hc (isClosed_lattice b).measurableSet
  rw [← lattice_eq_preimage] at h
  have hq : (0 : ℝ) < LocalField.residueCardinality F := by
    exact_mod_cast (zero_lt_one.trans (LocalField.residueCardinality_gt_one F))
  simp only [Measure.real, h, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv]
  congr 1
  change (LocalField.residueNormalizedAbsoluteValue F (LocalField.uniformizer F ^ (b - a)))⁻¹ = _
  rw [habs, zpow_neg, inv_inv]

end Volume

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
