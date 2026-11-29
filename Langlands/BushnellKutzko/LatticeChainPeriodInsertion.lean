import Langlands.BushnellKutzko.CorestrictionLatticeDual

/-! # Inserting one lattice into each period of a lattice chain -/

noncomputable section

open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uO uK uV

variable {O : Type uO} {K : Type uK} {V : Type uV} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]

/-- The inverse image of `X` under multiplication by `c ^ (-q)`. For `c ≠ 0` this is the
`O`-submodule `c ^ q • X`. -/
def zpowSMulSubmodule (c : K) (q : ℤ) (X : Submodule O V) : Submodule O V :=
  X.comap (DistribSMul.toLinearMap O V (c ^ (-q)))

theorem mem_zpowSMulSubmodule {c : K} {q : ℤ} {X : Submodule O V} {v : V} :
    v ∈ zpowSMulSubmodule c q X ↔ c ^ (-q) • v ∈ X :=
  Iff.rfl

theorem zpowSMulSubmodule_mono (c : K) (q : ℤ) {X Y : Submodule O V} (h : X ≤ Y) :
    zpowSMulSubmodule c q X ≤ zpowSMulSubmodule c q Y :=
  Submodule.comap_mono h

theorem zpowSMulSubmodule_zero (c : K) (X : Submodule O V) : zpowSMulSubmodule c 0 X = X := by
  ext v
  simp [mem_zpowSMulSubmodule]

theorem zpowSMulSubmodule_lt {c : K} (hc : c ≠ 0) (q : ℤ) {X Y : Submodule O V} (h : X < Y) :
    zpowSMulSubmodule c q X < zpowSMulSubmodule c q Y := by
  have key : ∀ v : V, c ^ (-q) • c ^ q • v = v := fun v => by
    rw [smul_smul, ← zpow_add₀ hc, neg_add_cancel, zpow_zero, one_smul]
  refine lt_of_le_not_ge (zpowSMulSubmodule_mono c q h.le) fun h' => h.not_ge fun v hv => ?_
  have hv' : c ^ q • v ∈ zpowSMulSubmodule c q Y := by
    rw [mem_zpowSMulSubmodule, key]
    exact hv
  have := h' hv'
  rwa [mem_zpowSMulSubmodule, key] at this

section DVR

variable [IsDomain O] [IsDiscreteValuationRing O] {π : O}

theorem zpowSMulSubmodule_add_one (hπ : Irreducible π) (hc : algebraMap O K π ≠ 0) (q : ℤ)
    (X : Submodule O V) :
    zpowSMulSubmodule (algebraMap O K π) (q + 1) X =
      Ring.jacobson O • zpowSMulSubmodule (algebraMap O K π) q X := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, hπ.maximalIdeal_eq,
    Submodule.ideal_span_singleton_smul]
  ext v
  rw [Submodule.mem_smul_pointwise_iff_exists, mem_zpowSMulSubmodule]
  constructor
  · intro hv
    refine ⟨(algebraMap O K π)⁻¹ • v, ?_, ?_⟩
    · rw [mem_zpowSMulSubmodule, smul_smul, ← zpow_neg_one, ← zpow_add₀ hc]
      convert hv using 3
      ring
    · rw [← algebraMap_smul K π, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rintro ⟨w, hw, rfl⟩
    rw [mem_zpowSMulSubmodule] at hw
    rw [← algebraMap_smul K π w, smul_smul, ← zpow_add_one₀ hc]
    convert hw using 3
    ring

namespace LatticeChain

variable (L : LatticeChain O K V) (hπ : Irreducible π)

include L hπ in
/-- A uniformizer of a discrete valuation ring has nonzero image in `K` when a lattice chain
exists: otherwise one period would be the zero submodule. -/
theorem algebraMap_uniformizer_ne_zero : algebraMap O K π ≠ 0 := by
  intro h
  obtain ⟨v, hv, hv'⟩ := IsConcreteLE.exists_of_lt (L.lattice_succ_lt (0 + L.period))
  rw [L.lattice_add_period_uniformizer hπ 0, h] at hv
  rw [show (0 : ℤ) + L.period + 1 = 1 + L.period by ring,
    L.lattice_add_period_uniformizer hπ 1, h] at hv'
  obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
  exact hv' ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨0, zero_mem _, by simp⟩)

include hπ in
/-- Multiplication by a uniformizer moves a vector one period down the chain. -/
theorem uniformizer_smul_mem_add_period_iff (i : ℤ) (v : V) :
    algebraMap O K π • v ∈ L.lattice (i + L.period) ↔ v ∈ L.lattice i := by
  have hc := algebraMap_uniformizer_ne_zero L hπ
  rw [L.lattice_add_period_uniformizer hπ i, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w, hw, he⟩
    rwa [← smul_right_injective V hc he]
  · intro hv
    exact ⟨v, hv, rfl⟩

include hπ in
/-- Multiplication by the `k`-th power of a uniformizer moves a vector `k` periods. -/
theorem zpow_uniformizer_smul_mem_iff (k i : ℤ) (v : V) :
    algebraMap O K π ^ k • v ∈ L.lattice (i + k * L.period) ↔ v ∈ L.lattice i := by
  have hc := algebraMap_uniformizer_ne_zero L hπ
  induction k using Int.induction_on generalizing i v with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one₀ hc, mul_smul,
      show i + ((k : ℤ) + 1) * (L.period : ℤ) = (i + L.period) + k * L.period by ring]
    exact (ih (i + L.period) _).trans (L.uniformizer_smul_mem_add_period_iff hπ i v)
  | pred k ih =>
    rw [← L.uniformizer_smul_mem_add_period_iff hπ (i + (-(k : ℤ) - 1) * L.period), smul_smul,
      ← zpow_one_add₀ hc, show 1 + (-(k : ℤ) - 1) = -(k : ℤ) by ring,
      show i + (-(k : ℤ) - 1) * (L.period : ℤ) + L.period = i + -(k : ℤ) * L.period by ring]
    exact ih i v

include hπ in
/-- The lattice `q` periods down the chain is `ϖ ^ q` times the original one. -/
theorem lattice_period_mul_add (q i : ℤ) :
    L.lattice (L.period * q + i) = zpowSMulSubmodule (algebraMap O K π) q (L.lattice i) := by
  have hc := algebraMap_uniformizer_ne_zero L hπ
  ext v
  rw [mem_zpowSMulSubmodule, ← L.zpow_uniformizer_smul_mem_iff hπ q i, smul_smul,
    ← zpow_add₀ hc, add_neg_cancel, zpow_zero, one_smul,
    show i + q * (L.period : ℤ) = L.period * q + i by ring]


/-! ### The refined chain -/

variable (π) in
/-- The lattice in position `a` (with `0 ≤ a ≤ e`) of the `q`-th period of the refined chain:
`L_{eq}, …, L_{eq+i₀}`, then `ϖ ^ q N`, then `L_{eq+i₀+1}, …, L_{eq+e-1}`. -/
def insertBlock (i0 : ℤ) (N : Submodule O V) (q a : ℤ) : Submodule O V :=
  if a ≤ i0 then L.lattice (L.period * q + a)
  else if a = i0 + 1 then zpowSMulSubmodule (algebraMap O K π) q N
  else L.lattice (L.period * q + a - 1)

variable (π) in
/-- The lattices of the chain obtained by inserting `ϖ ^ q N` between `L_{eq+i₀}` and
`L_{eq+i₀+1}` for every `q`. -/
def insertLattice (i0 : ℤ) (N : Submodule O V) (j : ℤ) : Submodule O V :=
  L.insertBlock π i0 N (j / (L.period + 1)) (j % (L.period + 1))

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem insertLattice_eq (i0 : ℤ) (N : Submodule O V) {q a : ℤ} (h0 : 0 ≤ a)
    (h1 : a ≤ L.period) :
    L.insertLattice π i0 N ((L.period + 1) * q + a) = L.insertBlock π i0 N q a := by
  have hpos : (0 : ℤ) < L.period + 1 := by have := L.period_pos; omega
  obtain ⟨hq, ha⟩ := (Int.ediv_emod_unique hpos).2 ⟨add_comm _ _, h0, by omega⟩
  rw [insertLattice, hq, ha]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem exists_eq_add (j : ℤ) :
    ∃ q a : ℤ, 0 ≤ a ∧ a ≤ L.period ∧ j = (L.period + 1) * q + a := by
  have hpos : (0 : ℤ) < L.period + 1 := by have := L.period_pos; omega
  refine ⟨j / (L.period + 1), j % (L.period + 1), Int.emod_nonneg _ hpos.ne', ?_,
    (Int.emod_add_mul_ediv j _).symm.trans (add_comm _ _)⟩
  have := Int.emod_lt_of_pos j hpos
  omega

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem insertBlock_of_le (i0 : ℤ) (N : Submodule O V) (q : ℤ) {a : ℤ} (ha : a ≤ i0) :
    L.insertBlock π i0 N q a = L.lattice (L.period * q + a) := by
  simp [insertBlock, ha]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem insertBlock_of_eq (i0 : ℤ) (N : Submodule O V) (q : ℤ) :
    L.insertBlock π i0 N q (i0 + 1) = zpowSMulSubmodule (algebraMap O K π) q N := by
  simp [insertBlock]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem insertBlock_of_gt (i0 : ℤ) (N : Submodule O V) (q : ℤ) {a : ℤ} (ha : i0 + 1 < a) :
    L.insertBlock π i0 N q a = L.lattice (L.period * q + a - 1) := by
  simp [insertBlock, show ¬ a ≤ i0 by omega, show a ≠ i0 + 1 by omega]

section Insert

variable {i0 : ℤ} {N : Submodule O V} (h0 : 0 ≤ i0) (hd : i0 < L.period)
  (h1 : L.lattice (i0 + 1) < N) (h2 : N < L.lattice i0)

include hπ h1 h2 in
/-- Each inserted lattice lies between two consecutive lattices of the original chain. -/
theorem exists_lattice_le_insertBlock (q : ℤ) {a : ℤ} (ha0 : 0 ≤ a) (ha : a ≤ L.period) :
    ∃ i, L.lattice (i + 1) ≤ L.insertBlock π i0 N q a ∧
      L.insertBlock π i0 N q a ≤ L.lattice i := by
  rcases (show a ≤ i0 ∨ a = i0 + 1 ∨ i0 + 1 < a by omega) with h | rfl | h
  · rw [L.insertBlock_of_le i0 N q h]
    exact ⟨L.period * q + a, (L.lattice_succ_lt _).le, le_rfl⟩
  · rw [L.insertBlock_of_eq i0 N q]
    refine ⟨L.period * q + i0, ?_, ?_⟩
    · rw [add_assoc, L.lattice_period_mul_add hπ]
      exact zpowSMulSubmodule_mono _ q h1.le
    · rw [L.lattice_period_mul_add hπ]
      exact zpowSMulSubmodule_mono _ q h2.le
  · rw [L.insertBlock_of_gt i0 N q h]
    exact ⟨L.period * q + a - 1, (L.lattice_succ_lt _).le, le_rfl⟩

include hπ h1 h2 in
theorem isLattice_insertLattice (j : ℤ) : (L.insertLattice π i0 N j).IsLattice K := by
  obtain ⟨q, a, ha0, ha, rfl⟩ := L.exists_eq_add j
  rw [L.insertLattice_eq i0 N ha0 ha]
  obtain ⟨i, hi1, hi2⟩ := L.exists_lattice_le_insertBlock hπ h1 h2 q ha0 ha
  have := L.isLattice (i + 1)
  exact Submodule.IsLattice.of_le_of_isLattice_of_fg K hi1 ((L.isLattice i).1.of_le hi2)

include hπ h0 hd h1 h2 in
theorem insertLattice_succ_lt (j : ℤ) :
    L.insertLattice π i0 N (j + 1) < L.insertLattice π i0 N j := by
  have hc := algebraMap_uniformizer_ne_zero L hπ
  obtain ⟨q, a, ha0, ha, rfl⟩ := L.exists_eq_add j
  rw [L.insertLattice_eq i0 N ha0 ha]
  rcases (show a < L.period ∨ a = L.period by omega) with had | rfl
  · rw [show (L.period + 1) * q + a + 1 = (L.period + 1) * q + (a + 1) by ring,
      L.insertLattice_eq i0 N (by omega) (by omega)]
    rcases (show a < i0 ∨ a = i0 ∨ a = i0 + 1 ∨ i0 + 1 < a by omega) with h | rfl | rfl | h
    · rw [L.insertBlock_of_le i0 N q (by omega), L.insertBlock_of_le i0 N q h.le, ← add_assoc]
      exact L.lattice_succ_lt _
    · rw [L.insertBlock_of_eq a N q, L.insertBlock_of_le a N q le_rfl,
        L.lattice_period_mul_add hπ]
      exact zpowSMulSubmodule_lt hc q h2
    · rw [L.insertBlock_of_gt i0 N q (by omega), L.insertBlock_of_eq i0 N q,
        show L.period * q + (i0 + 1 + 1) - 1 = L.period * q + (i0 + 1) by ring,
        L.lattice_period_mul_add hπ]
      exact zpowSMulSubmodule_lt hc q h1
    · rw [L.insertBlock_of_gt i0 N q (by omega), L.insertBlock_of_gt i0 N q h,
        show L.period * q + (a + 1) - 1 = L.period * q + a - 1 + 1 by ring]
      exact L.lattice_succ_lt _
  · rw [show (L.period + 1) * q + L.period + 1 = (L.period + 1) * (q + 1) + 0 by ring,
      L.insertLattice_eq i0 N le_rfl (by omega), L.insertBlock_of_le i0 N (q + 1) h0]
    rcases (show (L.period : ℤ) = i0 + 1 ∨ i0 + 1 < L.period by omega) with h | h
    · rw [show L.insertBlock π i0 N q L.period = zpowSMulSubmodule (algebraMap O K π) q N by
          rw [h]; exact L.insertBlock_of_eq i0 N q,
        show (L.period : ℤ) * (q + 1) + 0 = L.period * q + (i0 + 1) by linear_combination h,
        L.lattice_period_mul_add hπ]
      exact zpowSMulSubmodule_lt hc q h1
    · rw [L.insertBlock_of_gt i0 N q h,
        show (L.period : ℤ) * (q + 1) + 0 = L.period * q + L.period - 1 + 1 by ring]
      exact L.lattice_succ_lt _

include hπ in
theorem insertLattice_add_period (j : ℤ) :
    L.insertLattice π i0 N (j + ((L.period + 1 : ℕ) : ℤ)) =
      Ring.jacobson O • L.insertLattice π i0 N j := by
  have hc := algebraMap_uniformizer_ne_zero L hπ
  obtain ⟨q, a, ha0, ha, rfl⟩ := L.exists_eq_add j
  rw [show (L.period + 1) * q + a + ((L.period + 1 : ℕ) : ℤ) = (L.period + 1) * (q + 1) + a by
      push_cast; ring,
    L.insertLattice_eq i0 N ha0 ha, L.insertLattice_eq i0 N ha0 ha]
  unfold insertBlock
  split_ifs
  · rw [show (L.period : ℤ) * (q + 1) + a = L.period * q + a + L.period by ring,
      L.lattice_add_period]
  · exact zpowSMulSubmodule_add_one hπ hc q N
  · rw [show (L.period : ℤ) * (q + 1) + a - 1 = L.period * q + a - 1 + L.period by ring,
      L.lattice_add_period]

/-- The `O`-lattice chain obtained from `L` by inserting, for every `q`, the lattice `ϖ ^ q N`
between `L_{eq+i₀}` and `L_{eq+i₀+1}`, where `e` is the period of `L` and
`L_{i₀+1} ⊊ N ⊊ L_{i₀}`. -/
def insertChain : LatticeChain O K V where
  lattice := L.insertLattice π i0 N
  isLattice := L.isLattice_insertLattice hπ h1 h2
  lattice_succ_lt := L.insertLattice_succ_lt hπ h0 hd h1 h2
  exists_period := ⟨L.period + 1, Nat.succ_pos _, L.insertLattice_add_period hπ⟩

theorem insertChain_lattice (j : ℤ) :
    (L.insertChain hπ h0 hd h1 h2).lattice j = L.insertLattice π i0 N j :=
  rfl

/-- The refined chain has one more lattice in each period. -/
theorem period_insertChain : (L.insertChain hπ h0 hd h1 h2).period = L.period + 1 :=
  ((L.insertChain hπ h0 hd h1 h2).period_unique (L.insertLattice_add_period hπ)).symm

theorem insertChain_lattice_zero : (L.insertChain hπ h0 hd h1 h2).lattice 0 = L.lattice 0 := by
  rw [insertChain_lattice, show (0 : ℤ) = (L.period + 1) * 0 + 0 by ring,
    L.insertLattice_eq i0 N le_rfl (by omega), L.insertBlock_of_le i0 N 0 h0]
  simp

/-- Every lattice of `L` is a lattice of the refined chain. -/
theorem exists_insertChain_lattice_eq (i : ℤ) :
    ∃ j, (L.insertChain hπ h0 hd h1 h2).lattice j = L.lattice i := by
  have hpos : (0 : ℤ) < L.period := by exact_mod_cast L.period_pos
  have ha0 := Int.emod_nonneg i hpos.ne'
  have had := Int.emod_lt_of_pos i hpos
  have hi : (L.period : ℤ) * (i / L.period) + i % L.period = i := by
    rw [add_comm]; exact Int.emod_add_mul_ediv i _
  rcases le_or_gt (i % L.period) i0 with h | h
  · refine ⟨(L.period + 1) * (i / L.period) + i % L.period, ?_⟩
    rw [insertChain_lattice, L.insertLattice_eq i0 N ha0 had.le, L.insertBlock_of_le i0 N _ h,
      hi]
  · refine ⟨(L.period + 1) * (i / L.period) + (i % L.period + 1), ?_⟩
    rw [insertChain_lattice, L.insertLattice_eq i0 N (by omega) (by omega),
      L.insertBlock_of_gt i0 N _ (by omega),
      show (L.period : ℤ) * (i / L.period) + (i % L.period + 1) - 1 =
        L.period * (i / L.period) + i % L.period by ring, hi]

/-- In the first period, the refined chain agrees with `L` up to position `i₀`. -/
theorem insertChain_lattice_of_le {a : ℤ} (ha0 : 0 ≤ a) (ha : a ≤ i0) :
    (L.insertChain hπ h0 hd h1 h2).lattice a = L.lattice a := by
  rw [insertChain_lattice, show a = (L.period + 1) * 0 + a by ring,
    L.insertLattice_eq i0 N ha0 (by omega), L.insertBlock_of_le i0 N 0 ha]
  simp

/-- The inserted lattice `N` sits in position `i₀ + 1` of the refined chain. -/
theorem insertChain_lattice_succ_self : (L.insertChain hπ h0 hd h1 h2).lattice (i0 + 1) = N := by
  rw [insertChain_lattice, show i0 + 1 = (L.period + 1) * 0 + (i0 + 1) by ring,
    L.insertLattice_eq i0 N (by omega) (by omega), L.insertBlock_of_eq i0 N 0,
    zpowSMulSubmodule_zero]

/-- After position `i₀ + 1`, the lattices of the first period of `L` are shifted by one. -/
theorem insertChain_lattice_succ_of_lt {a : ℤ} (ha0 : i0 < a) (ha : a ≤ L.period) :
    (L.insertChain hπ h0 hd h1 h2).lattice (a + 1) = L.lattice a := by
  rw [insertChain_lattice]
  rcases (show a < L.period ∨ a = L.period by omega) with h | rfl
  · rw [show a + 1 = (L.period + 1) * 0 + (a + 1) by ring,
      L.insertLattice_eq i0 N (by omega) (by omega), L.insertBlock_of_gt i0 N 0 (by omega)]
    simp
  · rw [show (L.period : ℤ) + 1 = (L.period + 1) * 1 + 0 by ring,
      L.insertLattice_eq i0 N le_rfl (by omega), L.insertBlock_of_le i0 N 1 h0]
    simp

/-- An endomorphism raising the refined chain by one step maps `L_i` into `L_{i+1}` for every
`0 ≤ i < e` with `i ≠ i₀`, where `e` is the period of `L`, and it maps `L_{i₀}` into `N` and `N`
into `L_{i₀+1}`. -/
theorem mapsTo_of_mem_insertChain_endFiltration {x : Module.End K V}
    (hx : x ∈ (L.insertChain hπ h0 hd h1 h2).endFiltration 1) :
    (∀ i : ℤ, 0 ≤ i → i < L.period → i ≠ i0 → ∀ v ∈ L.lattice i, x v ∈ L.lattice (i + 1)) ∧
      (∀ v ∈ L.lattice i0, x v ∈ N) ∧ ∀ v ∈ N, x v ∈ L.lattice (i0 + 1) := by
  rw [mem_endFiltration] at hx
  refine ⟨fun i hi0 hi hne v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rcases (show i < i0 ∨ i0 < i by omega) with h | h
    · rw [← L.insertChain_lattice_of_le hπ h0 hd h1 h2 hi0 h.le] at hv
      have := hx i v hv
      rwa [L.insertChain_lattice_of_le hπ h0 hd h1 h2 (by omega) (by omega)] at this
    · rw [← L.insertChain_lattice_succ_of_lt hπ h0 hd h1 h2 h hi.le] at hv
      have := hx (i + 1) v hv
      rwa [L.insertChain_lattice_succ_of_lt hπ h0 hd h1 h2 (by omega) (by omega)] at this
  · rw [← L.insertChain_lattice_of_le hπ h0 hd h1 h2 h0 le_rfl] at hv
    have := hx i0 v hv
    rwa [L.insertChain_lattice_succ_self] at this
  · rw [← L.insertChain_lattice_succ_self hπ h0 hd h1 h2] at hv
    have := hx (i0 + 1) v hv
    rwa [L.insertChain_lattice_succ_of_lt hπ h0 hd h1 h2 (by omega) (by omega)] at this

end Insert

end LatticeChain

end DVR

end Langlands.BushnellKutzko
