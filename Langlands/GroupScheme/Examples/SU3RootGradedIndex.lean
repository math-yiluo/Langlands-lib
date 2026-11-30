import Langlands.GroupScheme.Examples.SU3RootQuotientJumps
import Langlands.GroupScheme.Examples.SU3RootScaling
import Langlands.GroupScheme.Examples.SU3RootHeisenbergComparison
import Mathlib.GroupTheory.Index

/-!
# Graded indices of the root filtration of the quadratic root parameters

Let `L / K` be a separable quadratic extension with conjugation `σ` and `ω` a `σ`-invariant
additive valuation on `L` with values in `WithTop ℝ`. On the group `Parameters c` of pairs
`(u, v)` with `v + σ v = u σ u`, the filtration subgroups are
`filtration ω r = {ω v ≥ 2r}`, and this module adds their strict versions
`filtrationPlus ω r = {ω v > 2r}` and `centralFiltrationPlus ω s = {u = 0, ω v > s}`.

The index `[filtration ω r : filtrationPlus ω r]` is computed in terms of the jump sets
`quotientJumpValues ω` and `centralJumpValues ω` (`relIndex_filtrationPlus`): it is the product
of `residueIndex ω = [{ω ≥ 0} : {ω > 0}]` if `r` is a quotient jump (and `1` otherwise) and of
`residueIndex (ω|_K)` if `2r` is a central jump (and `1` otherwise). This is the computation in
the proof of Kaletha–Prasad, Lemma 3.2.5, for the root groups of a quasi-split unitary group in
three variables: the image of the filtration under the first coordinate is a fractional ideal of
`L` (it is stable under the scalings `Parameters.scale` by integral elements), and the central
part is a fractional ideal of the trace-zero line `K · y₀`.

The splitting of the index uses `relIndex_eq_relIndex_map_mul_relIndex_inf_ker`: for a
homomorphism `f` with central kernel, `[K : H] = [f K : f H] · [K ∩ ker f : H ∩ ker f]`.
-/

noncomputable section

open scoped Pointwise

universe u v

namespace Langlands.GroupScheme

/-- **Index through a homomorphism with central kernel.** If `f : G →* G'` has central kernel
and `H ≤ K`, then `[K : H] = [f K : f H] · [K ∩ ker f : H ∩ ker f]`. -/
theorem relIndex_eq_relIndex_map_mul_relIndex_inf_ker {G G' : Type*} [Group G] [Group G']
    (f : G →* G') (hf : f.ker ≤ Subgroup.center G) {H K : Subgroup G} (hHK : H ≤ K) :
    H.relIndex K = (H.map f).relIndex (K.map f) * (H ⊓ f.ker).relIndex (K ⊓ f.ker) := by
  set N := K ⊓ f.ker with hN
  have hNH : N ≤ Subgroup.normalizer (H : Set G) :=
    (inf_le_right.trans hf).trans (Subgroup.center_le_normalizer _)
  have h1 : H.relIndex N = H.relIndex (N ⊔ H) :=
    letI := Subgroup.normal_subgroupOf_of_le_normalizer hNH
    letI := Subgroup.normal_subgroupOf_sup_of_le_normalizer hNH
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient N H hNH).toEquiv
  have hM : N ⊔ H = (H.map f).comap f ⊓ K := by
    apply le_antisymm
    · refine sup_le (le_inf ?_ inf_le_left) (le_inf (Subgroup.le_comap_map f H) hHK)
      intro x hx
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp (Subgroup.mem_inf.mp hx).2]
      exact (H.map f).one_mem
    · rintro x ⟨hx, hxK⟩
      obtain ⟨h, hh, hfx⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hx)
      have hn : h⁻¹ * x ∈ N :=
        ⟨K.mul_mem (K.inv_mem (hHK hh)) hxK, MonoidHom.mem_ker.mpr (by
          rw [map_mul, map_inv, hfx, inv_mul_cancel])⟩
      have := (N ⊔ H).mul_mem (Subgroup.mem_sup_right hh) (Subgroup.mem_sup_left hn)
      simpa using this
  rw [← Subgroup.relIndex_mul_relIndex H (N ⊔ H) K le_sup_right (sup_le inf_le_left hHK), ← h1,
    hM, Subgroup.inf_relIndex_right, Subgroup.relIndex_comap, mul_comm,
    ← Subgroup.inf_relIndex_right H N, hN, ← inf_assoc, inf_eq_left.mpr hHK]

namespace SU3Root

/-! ### Valuation balls -/

section Balls

variable {M : Type*} [Ring M] (ω : AddValuation M (WithTop ℝ))

/-- The additive subgroup `{x | r ≤ ω x}`. -/
def valuationBall (r : ℝ) : AddSubgroup M where
  carrier := {x | (r : WithTop ℝ) ≤ ω x}
  zero_mem' := by simp [AddValuation.map_zero]
  add_mem' hx hy := ω.map_le_add hx hy
  neg_mem' hx := by
    change (r : WithTop ℝ) ≤ ω (-_)
    rwa [AddValuation.map_neg]

/-- The additive subgroup `{x | r < ω x}`. -/
def valuationStrictBall (r : ℝ) : AddSubgroup M where
  carrier := {x | (r : WithTop ℝ) < ω x}
  zero_mem' := by simp [AddValuation.map_zero]
  add_mem' hx hy := ω.map_lt_add hx hy
  neg_mem' hx := by
    change (r : WithTop ℝ) < ω (-_)
    rwa [AddValuation.map_neg]

@[simp] theorem mem_valuationBall (r : ℝ) (x : M) :
    x ∈ valuationBall ω r ↔ (r : WithTop ℝ) ≤ ω x := Iff.rfl

@[simp] theorem mem_valuationStrictBall (r : ℝ) (x : M) :
    x ∈ valuationStrictBall ω r ↔ (r : WithTop ℝ) < ω x := Iff.rfl

/-- The residue index `[{ω ≥ 0} : {ω > 0}]` of an additive valuation: the cardinality of its
residue ring when it is finite, and `0` when it is infinite. -/
def residueIndex : ℕ :=
  (valuationStrictBall ω 0).relIndex (valuationBall ω 0)

end Balls

/-! ### Arithmetic in `WithTop ℝ` -/

theorem coe_le_add_coe_self_iff (ρ : ℝ) (t : WithTop ℝ) :
    (ρ : WithTop ℝ) ≤ t + ρ ↔ 0 ≤ t := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe t =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe, ← WithTop.coe_zero, WithTop.coe_le_coe]
    constructor <;> intro h <;> linarith

theorem coe_lt_add_coe_self_iff (ρ : ℝ) (t : WithTop ℝ) :
    (ρ : WithTop ℝ) < t + ρ ↔ 0 < t := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe t =>
    rw [← WithTop.coe_add, WithTop.coe_lt_coe, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    constructor <;> intro h <;> linarith

theorem coe_lt_halfTop_iff (r : ℝ) (t : WithTop ℝ) :
    (r : WithTop ℝ) < halfTop t ↔ (↑(2 * r) : WithTop ℝ) < t := by
  induction t using WithTop.recTopCoe with
  | top => simp only [halfTop_top, WithTop.coe_lt_top]
  | coe t =>
    simp only [halfTop_coe, WithTop.coe_lt_coe]
    constructor <;> intro h <;> linarith

theorem coe_double_lt_add_self_iff (r : ℝ) (t : WithTop ℝ) :
    (↑(2 * r) : WithTop ℝ) < t + t ↔ (r : WithTop ℝ) < t := by
  induction t using WithTop.recTopCoe with
  | top => simp only [WithTop.add_top, WithTop.coe_lt_top]
  | coe t =>
    rw [← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
    constructor <;> intro h <;> linarith

theorem coe_two_mul_lt_add {r : ℝ} {a b : WithTop ℝ} (ha : (r : WithTop ℝ) < a)
    (hb : (r : WithTop ℝ) < b) : (↑(2 * r) : WithTop ℝ) < a + b := by
  induction a using WithTop.recTopCoe with
  | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top _
    | coe b =>
      rw [WithTop.coe_lt_coe] at ha hb
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      linarith

/-- Adding a nonnegative value twice keeps a lower bound. -/
theorem le_add_add_of_nonneg {a b t : WithTop ℝ} (ht : 0 ≤ t) (ha : a ≤ b) :
    a ≤ t + t + b :=
  ha.trans (le_add_of_nonneg_left (add_nonneg ht ht))

/-- Adding a positive value twice makes a finite lower bound strict. -/
theorem lt_add_add_of_pos {r : ℝ} {b t : WithTop ℝ} (ht : 0 < t) (hb : (r : WithTop ℝ) ≤ b) :
    (r : WithTop ℝ) < t + t + b := by
  induction b using WithTop.recTopCoe with
  | top => simp
  | coe b =>
    induction t using WithTop.recTopCoe with
    | top => simp
    | coe t =>
      rw [WithTop.coe_le_coe] at hb
      rw [← WithTop.coe_zero, WithTop.coe_lt_coe] at ht
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
      linarith

/-- Adding a nonnegative value twice keeps a strict lower bound. -/
theorem lt_add_add_of_nonneg {a b t : WithTop ℝ} (ht : 0 ≤ t) (ha : a < b) :
    a < t + t + b :=
  ha.trans_le (le_add_of_nonneg_left (add_nonneg ht ht))

namespace Parameters

/-! ### Strict filtrations -/

section Strict

variable {L : Type u} [Field L] {c : RingInvolution L}
  (omega : AddValuation L (WithTop ℝ))
  (hinv : ∀ z : L, omega (c.bar z) = omega z)

/-- The strict root filtration `{x | 2r < ω(x.second)}`, the union of the root filtrations at
depths larger than `r`. -/
def filtrationPlus (r : ℝ) : Subgroup (Parameters c) where
  carrier := {x | (↑(2 * r) : WithTop ℝ) < omega x.second}
  one_mem' := by
    change (↑(2 * r) : WithTop ℝ) < omega (1 : Parameters c).second
    rw [second_one, AddValuation.map_zero]
    exact WithTop.coe_lt_top _
  mul_mem' := by
    intro x y hx hy
    change (↑(2 * r) : WithTop ℝ) < omega (x * y).second
    rw [second_mul]
    apply omega.map_lt_add (omega.map_lt_add hx hy)
    have hx' : (r : WithTop ℝ) < omega x.first :=
      (coe_double_lt_add_self_iff r _).mp (hx.trans_le (second_le_first_add_first omega hinv x))
    have hy' : (r : WithTop ℝ) < omega y.first :=
      (coe_double_lt_add_self_iff r _).mp (hy.trans_le (second_le_first_add_first omega hinv y))
    rw [omega.map_mul, hinv]
    exact coe_two_mul_lt_add hx' hy'
  inv_mem' := by
    intro x hx
    change (↑(2 * r) : WithTop ℝ) < omega x⁻¹.second
    rwa [second_inv, hinv]

@[simp] theorem mem_filtrationPlus (r : ℝ) (x : Parameters c) :
    x ∈ filtrationPlus omega hinv r ↔ (↑(2 * r) : WithTop ℝ) < omega x.second := Iff.rfl

theorem mem_filtrationPlus_iff_depth (r : ℝ) (x : Parameters c) :
    x ∈ filtrationPlus omega hinv r ↔ (r : WithTop ℝ) < depthA omega x :=
  (coe_lt_halfTop_iff r (omega x.second)).symm

theorem filtrationPlus_le_filtration (r : ℝ) :
    filtrationPlus omega hinv r ≤ filtration omega hinv r :=
  fun _ hx => (show (↑(2 * r) : WithTop ℝ) < _ from hx).le

/-- The strict central filtration `{x | x.first = 0, s < ω(x.second)}`. -/
def centralFiltrationPlus (s : ℝ) : Subgroup (Parameters c) where
  carrier := {x | x.first = 0 ∧ (s : WithTop ℝ) < omega x.second}
  one_mem' := by simp [AddValuation.map_zero]
  mul_mem' := by
    intro x y hx hy
    refine ⟨by simp [hx.1, hy.1], ?_⟩
    change (s : WithTop ℝ) < omega (x * y).second
    rw [second_mul, hx.1, zero_mul, add_zero]
    exact omega.map_lt_add hx.2 hy.2
  inv_mem' := by
    intro x hx
    refine ⟨by simp [hx.1], ?_⟩
    change (s : WithTop ℝ) < omega x⁻¹.second
    rw [second_inv, hinv]
    exact hx.2

@[simp] theorem mem_centralFiltrationPlus (s : ℝ) (x : Parameters c) :
    x ∈ centralFiltrationPlus omega hinv s ↔
      x.first = 0 ∧ (s : WithTop ℝ) < omega x.second := Iff.rfl

theorem centralFiltrationPlus_le_centralFiltration (s : ℝ) :
    centralFiltrationPlus omega hinv s ≤ centralFiltration omega hinv s :=
  fun _ hx => ⟨hx.1, le_of_lt hx.2⟩

theorem filtration_inf_central (r : ℝ) :
    filtration omega hinv r ⊓ central c = centralFiltration omega hinv (2 * r) := by
  ext x
  simp only [Subgroup.mem_inf, mem_filtration, mem_central, mem_centralFiltration]
  exact and_comm

theorem filtrationPlus_inf_central (r : ℝ) :
    filtrationPlus omega hinv r ⊓ central c = centralFiltrationPlus omega hinv (2 * r) := by
  ext x
  simp only [Subgroup.mem_inf, mem_filtrationPlus, mem_central, mem_centralFiltrationPlus]
  exact and_comm

end Strict

/-! ### Scaling by integral elements -/

section Scaling

variable {L : Type u} [Field L] {c : RingInvolution L}
  (omega : AddValuation L (WithTop ℝ))
  (hinv : ∀ z : L, omega (c.bar z) = omega z)

include hinv in
theorem omega_second_scale (a : L) (x : Parameters c) :
    omega (scale a x).second = omega a + omega a + omega x.second := by
  rw [second_scale, omega.map_mul, omega.map_mul, hinv]

include hinv in
theorem scale_mem_filtration {r : ℝ} {x : Parameters c} (hx : x ∈ filtration omega hinv r)
    {a : L} (ha : 0 ≤ omega a) : scale a x ∈ filtration omega hinv r := by
  change _ ≤ omega (scale a x).second
  rw [omega_second_scale omega hinv]
  exact le_add_add_of_nonneg ha hx

include hinv in
theorem scale_mem_filtrationPlus_of_pos {r : ℝ} {x : Parameters c}
    (hx : x ∈ filtration omega hinv r) {a : L} (ha : 0 < omega a) :
    scale a x ∈ filtrationPlus omega hinv r := by
  change _ < omega (scale a x).second
  rw [omega_second_scale omega hinv]
  exact lt_add_add_of_pos ha hx

include hinv in
theorem scale_mem_filtrationPlus {r : ℝ} {x : Parameters c}
    (hx : x ∈ filtrationPlus omega hinv r) {a : L} (ha : 0 ≤ omega a) :
    scale a x ∈ filtrationPlus omega hinv r := by
  change _ < omega (scale a x).second
  rw [omega_second_scale omega hinv]
  exact lt_add_add_of_nonneg ha hx

end Scaling

/-! ### The quotient by the central subgroup -/

section Quotient

variable {L : Type u} [Field L] {c : RingInvolution L}
  (omega : AddValuation L (WithTop ℝ))
  (hinv : ∀ z : L, omega (c.bar z) = omega z)

/-- A ball of `L` is the image of the ball at `0` under multiplication by an element of the
given value. -/
theorem valuationBall_eq_map_mulLeft {u : L} {ρ : ℝ} (hu : omega u = ρ) (hu0 : u ≠ 0) :
    valuationBall omega ρ = (valuationBall omega 0).map (AddMonoidHom.mulLeft u) := by
  ext x
  simp only [mem_valuationBall, AddSubgroup.mem_map, AddMonoidHom.coe_mulLeft]
  constructor
  · intro hx
    refine ⟨u⁻¹ * x, ?_, by field_simp⟩
    have hx' : omega x = omega (u⁻¹ * x) + ρ := by
      rw [← hu, ← omega.map_mul, mul_comm, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    rw [hx'] at hx
    exact (coe_le_add_coe_self_iff ρ _).mp hx
  · rintro ⟨y, hy, rfl⟩
    rw [omega.map_mul, hu, add_comm]
    exact (coe_le_add_coe_self_iff ρ _).mpr hy

theorem valuationStrictBall_eq_map_mulLeft {u : L} {ρ : ℝ} (hu : omega u = ρ) (hu0 : u ≠ 0) :
    valuationStrictBall omega ρ =
      (valuationStrictBall omega 0).map (AddMonoidHom.mulLeft u) := by
  ext x
  simp only [mem_valuationStrictBall, AddSubgroup.mem_map, AddMonoidHom.coe_mulLeft]
  constructor
  · intro hx
    refine ⟨u⁻¹ * x, ?_, by field_simp⟩
    have hx' : omega x = omega (u⁻¹ * x) + ρ := by
      rw [← hu, ← omega.map_mul, mul_comm, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    rw [hx'] at hx
    exact (coe_lt_add_coe_self_iff ρ _).mp hx
  · rintro ⟨y, hy, rfl⟩
    rw [omega.map_mul, hu, add_comm]
    exact (coe_lt_add_coe_self_iff ρ _).mpr hy

/-- The index of the balls at a finite value equals the residue index. -/
theorem relIndex_valuationStrictBall {ρ : ℝ} (h : ∃ u : L, omega u = ρ) :
    (valuationStrictBall omega ρ).relIndex (valuationBall omega ρ) = residueIndex omega := by
  obtain ⟨u, hu⟩ := h
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hu
    exact WithTop.top_ne_coe hu
  rw [valuationBall_eq_map_mulLeft omega hu hu0, valuationStrictBall_eq_map_mulLeft omega hu hu0,
    AddSubgroup.relIndex_map_map_of_injective _ _ (mul_right_injective₀ hu0)]
  rfl

open scoped Classical in
/-- **The first-coordinate graded piece.** The image of `filtration ω r` under the first
coordinate has index `residueIndex ω` over the image of `filtrationPlus ω r` if `r` is a quotient
jump, and index `1` otherwise. -/
theorem relIndex_map_firstHom (r : ℝ) :
    ((filtrationPlus omega hinv r).map (firstHom c)).relIndex
        ((filtration omega hinv r).map (firstHom c)) =
      if r ∈ quotientJumpValues (c := c) omega then residueIndex omega else 1 := by
  split_ifs with hr
  · obtain ⟨p₀, hp₀, hnot⟩ := Set.not_subset.mp hr
    have hp₀' : p₀ ∈ filtration omega hinv r := (mem_filtration_iff_depth omega hinv r p₀).mpr hp₀
    -- No point of the strict filtration has the first coordinate of `p₀`.
    have hkey : ∀ p ∈ filtrationPlus omega hinv r, p.first ≠ p₀.first := by
      intro p hp hfirst
      apply hnot
      refine Set.mem_mul.mpr ⟨p, (mem_filtrationPlus_iff_depth omega hinv r p).mp hp,
        p⁻¹ * p₀, ?_, by group⟩
      change (p⁻¹ * p₀).first = 0
      rw [first_mul, first_inv, hfirst, neg_add_cancel]
    have hu0 : p₀.first ≠ 0 := fun h0 =>
      hnot (mem_strict_mul_central_of_first_eq_zero omega r p₀ h0)
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, omega p₀.first = ρ :=
      WithTop.ne_top_iff_exists.mp ((omega.ne_top_iff).mpr hu0) |>.imp fun _ h => h.symm
    -- The two images are the balls at `ω(p₀.first)`.
    have himage : (filtration omega hinv r).map (firstHom c) =
        AddSubgroup.toSubgroup (valuationBall omega ρ) := by
      ext x
      simp only [Subgroup.mem_map, Multiplicative.mem_toSubgroup, mem_valuationBall]
      constructor
      · rintro ⟨p, hp, rfl⟩
        change (ρ : WithTop ℝ) ≤ omega p.first
        by_contra hlt
        push Not at hlt
        have hpf : p.first ≠ 0 := by
          rintro h0
          rw [h0, AddValuation.map_zero] at hlt
          exact not_top_lt hlt
        obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, omega p.first = σ :=
          WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt) |>.imp fun _ h => h.symm
        set a := p₀.first / p.first with ha
        have hap : a * p.first = p₀.first := by rw [ha]; field_simp
        have hapos : 0 < omega a := by
          have h := congrArg omega hap
          rw [omega.map_mul, hσ, hρ] at h
          rw [hσ] at hlt
          rw [← coe_lt_add_coe_self_iff σ, h]
          exact hlt
        exact hkey _ (scale_mem_filtrationPlus_of_pos omega hinv hp hapos) (by
          rw [first_scale, hap])
      · intro hx
        set a := Multiplicative.toAdd x / p₀.first with ha
        have hap : a * p₀.first = Multiplicative.toAdd x := by rw [ha]; field_simp
        have hanonneg : 0 ≤ omega a := by
          have h := congrArg omega hap
          rw [omega.map_mul, hρ] at h
          rw [← coe_le_add_coe_self_iff ρ, h]
          exact hx
        exact ⟨scale a p₀, scale_mem_filtration omega hinv hp₀' hanonneg, by
          change Multiplicative.ofAdd (scale a p₀).first = x
          rw [first_scale, hap]
          rfl⟩
    have himagePlus : (filtrationPlus omega hinv r).map (firstHom c) =
        AddSubgroup.toSubgroup (valuationStrictBall omega ρ) := by
      ext x
      simp only [Subgroup.mem_map, Multiplicative.mem_toSubgroup, mem_valuationStrictBall]
      constructor
      · rintro ⟨p, hp, rfl⟩
        change (ρ : WithTop ℝ) < omega p.first
        by_contra hle
        push Not at hle
        have hpf : p.first ≠ 0 := by
          rintro h0
          rw [h0, AddValuation.map_zero] at hle
          exact WithTop.top_ne_coe (le_antisymm hle le_top)
        obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, omega p.first = σ :=
          WithTop.ne_top_iff_exists.mp ((omega.ne_top_iff).mpr hpf) |>.imp fun _ h => h.symm
        set a := p₀.first / p.first with ha
        have hap : a * p.first = p₀.first := by rw [ha]; field_simp
        have hanonneg : 0 ≤ omega a := by
          have h := congrArg omega hap
          rw [omega.map_mul, hσ, hρ] at h
          rw [hσ] at hle
          rw [← coe_le_add_coe_self_iff σ, h]
          exact hle
        exact hkey _ (scale_mem_filtrationPlus omega hinv hp hanonneg) (by
          rw [first_scale, hap])
      · intro hx
        set a := Multiplicative.toAdd x / p₀.first with ha
        have hap : a * p₀.first = Multiplicative.toAdd x := by rw [ha]; field_simp
        have hapos : 0 < omega a := by
          have h := congrArg omega hap
          rw [omega.map_mul, hρ] at h
          rw [← coe_lt_add_coe_self_iff ρ, h]
          exact hx
        exact ⟨scale a p₀, scale_mem_filtrationPlus_of_pos omega hinv hp₀' hapos, by
          change Multiplicative.ofAdd (scale a p₀).first = x
          rw [first_scale, hap]
          rfl⟩
    rw [himage, himagePlus, AddSubgroup.relIndex_toSubgroup]
    exact relIndex_valuationStrictBall omega ⟨_, hρ⟩
  · rw [Subgroup.relIndex_eq_one]
    have hsub : {p : Parameters c | (r : WithTop ℝ) ≤ depthA omega p} ⊆
        {p : Parameters c | (r : WithTop ℝ) < depthA omega p} *
          (central c : Set (Parameters c)) := not_not.mp hr
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, z, hz, rfl⟩ :=
      Set.mem_mul.mp (hsub ((mem_filtration_iff_depth omega hinv r p).mp hp))
    refine ⟨q, (mem_filtrationPlus_iff_depth omega hinv r q).mpr hq, ?_⟩
    rw [map_mul, (firstHom c).mem_ker.mp hz, mul_one]

end Quotient

/-! ### The central part -/

section Central

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
  (omega : AddValuation L (WithTop ℝ))
  (hinv : ∀ z : L, omega ((fieldInvolution K L).bar z) = omega z)

/-- The central parameters `(0, a y₀)` for `a ∈ K`, for a trace-zero `y₀`. -/
def centralLine {y₀ : L} (hy₀ : y₀ + conjugation K L y₀ = 0) :
    Multiplicative K →* Parameters (fieldInvolution K L) where
  toFun a := ⟨(0, algebraMap K L (Multiplicative.toAdd a) * y₀), by
    simp only [fieldInvolution_bar, map_mul, AlgEquiv.commutes, map_zero, mul_zero]
    rw [← mul_add, hy₀, mul_zero]⟩
  map_one' := by
    apply ext
    · rfl
    · change algebraMap K L 0 * y₀ = 0
      simp
  map_mul' a b := by
    apply ext
    · change (0 : L) = 0 + 0
      simp
    · change algebraMap K L (Multiplicative.toAdd a + Multiplicative.toAdd b) * y₀ =
        algebraMap K L (Multiplicative.toAdd a) * y₀ +
          algebraMap K L (Multiplicative.toAdd b) * y₀ + 0 * conjugation K L 0
      simp [add_mul]

@[simp] theorem centralLine_first {y₀ : L} (hy₀ : y₀ + conjugation K L y₀ = 0)
    (a : Multiplicative K) : (centralLine hy₀ a).first = 0 := rfl

@[simp] theorem centralLine_second {y₀ : L} (hy₀ : y₀ + conjugation K L y₀ = 0)
    (a : Multiplicative K) :
    (centralLine hy₀ a).second = algebraMap K L (Multiplicative.toAdd a) * y₀ := rfl

theorem centralLine_injective {y₀ : L} (hy₀ : y₀ + conjugation K L y₀ = 0) (h0 : y₀ ≠ 0) :
    Function.Injective (centralLine hy₀) := by
  intro a b h
  have h2 := congrArg second h
  simp only [centralLine_second] at h2
  exact Multiplicative.toAdd.injective
    ((algebraMap K L).injective (mul_right_cancel₀ h0 h2))

/-- Every central parameter lies on the line through a nonzero trace-zero element. -/
theorem exists_centralLine_eq {y₀ : L} (hy₀ : y₀ + conjugation K L y₀ = 0) (h0 : y₀ ≠ 0)
    (p : Parameters (fieldInvolution K L)) (hp : p.first = 0) :
    ∃ a : Multiplicative K, centralLine hy₀ a = p := by
  have hps : conjugation K L p.second = -p.second := by
    have h := p.equation
    rw [hp, zero_mul, fieldInvolution_bar] at h
    exact eq_neg_of_add_eq_zero_right h
  have hy : conjugation K L y₀ = -y₀ := eq_neg_of_add_eq_zero_right hy₀
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_of_conjugation_eq K L
    (x := p.second / y₀) (by rw [map_div₀, hps, hy, neg_div_neg_eq])
  refine ⟨Multiplicative.ofAdd a, ext (by simp [hp]) ?_⟩
  rw [centralLine_second, toAdd_ofAdd, ha]
  field_simp

open scoped Classical in
/-- **The central graded piece.** The index of the strict central filtration in the central
filtration at `s` is the residue index of the restriction of `ω` to `K` if `s` is a central
jump, and `1` otherwise. -/
theorem relIndex_centralFiltrationPlus (s : ℝ) :
    (centralFiltrationPlus omega hinv s).relIndex (centralFiltration omega hinv s) =
      if s ∈ centralJumpValues (c := fieldInvolution K L) omega then
        residueIndex (omega.comap (algebraMap K L)) else 1 := by
  split_ifs with hs
  · obtain ⟨z, -, hz⟩ := (mem_centralJumpValues_iff omega s).mp hs
    set y₀ := z.val.second with hy₀def
    have hz1 : z.val.first = 0 := z.property
    have hy₀ : y₀ + conjugation K L y₀ = 0 := by
      have h := z.val.equation
      rw [hz1, zero_mul, fieldInvolution_bar] at h
      exact h
    have hzs : omega y₀ = s := hz
    have h0 : y₀ ≠ 0 := by
      rintro h
      rw [h, AddValuation.map_zero] at hzs
      exact WithTop.top_ne_coe hzs
    have hval : ∀ a : Multiplicative K, omega (centralLine hy₀ a).second =
        omega (algebraMap K L (Multiplicative.toAdd a)) + s := by
      intro a
      rw [centralLine_second, omega.map_mul, hzs]
    have hC : centralFiltration omega hinv s =
        (AddSubgroup.toSubgroup (valuationBall (omega.comap (algebraMap K L)) 0)).map
          (centralLine hy₀) := by
      ext p
      simp only [mem_centralFiltration, Subgroup.mem_map, Multiplicative.mem_toSubgroup,
        mem_valuationBall]
      constructor
      · rintro ⟨hp1, hp2⟩
        obtain ⟨a, rfl⟩ := exists_centralLine_eq hy₀ h0 p hp1
        refine ⟨a, ?_, rfl⟩
        rw [hval] at hp2
        exact (coe_le_add_coe_self_iff s _).mp hp2
      · rintro ⟨a, ha, rfl⟩
        refine ⟨rfl, ?_⟩
        rw [hval]
        exact (coe_le_add_coe_self_iff s _).mpr ha
    have hCP : centralFiltrationPlus omega hinv s =
        (AddSubgroup.toSubgroup (valuationStrictBall (omega.comap (algebraMap K L)) 0)).map
          (centralLine hy₀) := by
      ext p
      simp only [mem_centralFiltrationPlus, Subgroup.mem_map, Multiplicative.mem_toSubgroup,
        mem_valuationStrictBall]
      constructor
      · rintro ⟨hp1, hp2⟩
        obtain ⟨a, rfl⟩ := exists_centralLine_eq hy₀ h0 p hp1
        refine ⟨a, ?_, rfl⟩
        rw [hval] at hp2
        exact (coe_lt_add_coe_self_iff s _).mp hp2
      · rintro ⟨a, ha, rfl⟩
        refine ⟨rfl, ?_⟩
        rw [hval]
        exact (coe_lt_add_coe_self_iff s _).mpr ha
    rw [hC, hCP, Subgroup.relIndex_map_map_of_injective _ _ (centralLine_injective hy₀ h0),
      AddSubgroup.relIndex_toSubgroup]
    rfl
  · rw [Subgroup.relIndex_eq_one]
    intro p hp
    refine ⟨hp.1, ?_⟩
    by_contra hle
    apply hs
    rw [mem_centralJumpValues_iff]
    have hpz : p ∈ central (fieldInvolution K L) := hp.1
    refine ⟨⟨p, hpz⟩, ?_, le_antisymm (not_lt.mp hle) hp.2⟩
    intro h1
    have h1' : p = 1 := congrArg Subtype.val h1
    rw [h1'] at hle
    exact hle (by simp [AddValuation.map_zero])

open scoped Classical in
/-- **Graded index of the root filtration.** The index `[filtration ω r : filtrationPlus ω r]`
is the product of the residue index of `ω` if `r` is a quotient jump and of the residue index of
the restriction of `ω` to `K` if `2r` is a central jump. -/
theorem relIndex_filtrationPlus (r : ℝ) :
    (filtrationPlus omega hinv r).relIndex (filtration omega hinv r) =
      (if r ∈ quotientJumpValues (c := fieldInvolution K L) omega then
          residueIndex omega else 1) *
        (if 2 * r ∈ centralJumpValues (c := fieldInvolution K L) omega then
          residueIndex (omega.comap (algebraMap K L)) else 1) := by
  rw [relIndex_eq_relIndex_map_mul_relIndex_inf_ker (firstHom (fieldInvolution K L))
      (by rw [ker_firstHom]; exact central_le_center)
      (filtrationPlus_le_filtration omega hinv r),
    ker_firstHom, filtrationPlus_inf_central, filtration_inf_central,
    relIndex_map_firstHom, relIndex_centralFiltrationPlus]

end Central

end Parameters

end SU3Root

end Langlands.GroupScheme
