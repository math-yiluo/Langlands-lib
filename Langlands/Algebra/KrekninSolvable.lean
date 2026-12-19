import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum

/-! # Lie algebras with an automorphism of finite order with central fixed vectors

Kreknin's theorem in the eigenspace form: over a field containing a primitive `n`-th root of
unity `ω`, a Lie algebra with an endomorphism `σ` such that `σ ^ n = 1` and all orbit sums
`∑ⱼ σʲ x` are central (for instance, when `σ` fixes only central vectors) is solvable, of
derived length at most `2 ^ n - 1`.
-/

noncomputable section

open LieAlgebra Finset

open scoped Fin.NatCast

namespace Langlands.Algebra

namespace Kreknin

variable {F : Type*} [Field F] {L : Type*} [LieRing L] [LieAlgebra F L]

section Eigen

variable (σ : L →ₗ⁅F⁆ L) {n : ℕ} [NeZero n] (ω : F)

/-- The eigenvectors of `σ` for the eigenvalue `ω ^ i`. -/
def Eig (i : Fin n) : Set L := {x | σ x = ω ^ (i : ℕ) • x}

/-- The projection onto the eigenvalue `ω ^ i`, `(1/n) ∑ⱼ ω^(-ij) σʲ`. -/
def proj (i : Fin n) : L →ₗ[F] L :=
  (n : F)⁻¹ • ∑ j ∈ range n, ((ω⁻¹) ^ (i : ℕ)) ^ j • (σ.toLinearMap ^ j)

variable {σ ω}

omit [NeZero n] in
theorem proj_apply (i : Fin n) (x : L) :
    proj σ ω i x = (n : F)⁻¹ • ∑ j ∈ range n, ((ω⁻¹) ^ (i : ℕ)) ^ j • (σ.toLinearMap ^ j) x := by
  simp [proj, LinearMap.sum_apply]

omit [NeZero n] in
theorem pow_val_add (hω : IsPrimitiveRoot ω n) (a b : Fin n) :
    ω ^ ((a + b : Fin n) : ℕ) = ω ^ (a : ℕ) * ω ^ (b : ℕ) := by
  rw [Fin.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div ((a : ℕ) + b) n, pow_add, pow_mul, hω.pow_eq_one, one_pow,
    mul_one]

omit [NeZero n] in
theorem lie_mem_eig (hω : IsPrimitiveRoot ω n) {a b : Fin n} {x y : L} (hx : x ∈ Eig σ ω a)
    (hy : y ∈ Eig σ ω b) : ⁅x, y⁆ ∈ Eig σ ω (a + b) := by
  simp only [Eig, Set.mem_ofPred_eq] at *
  rw [LieHom.map_lie, hx, hy, smul_lie, lie_smul, smul_smul, pow_val_add hω, mul_comm]

omit [NeZero n] in
theorem pow_apply_of_mem_eig {a : Fin n} {x : L} (hx : x ∈ Eig σ ω a) (j : ℕ) :
    (σ.toLinearMap ^ j) x = (ω ^ (a : ℕ)) ^ j • x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, LieHom.coe_toLinearMap, hx, smul_smul,
      pow_succ]

omit [NeZero n] in
open scoped Classical in
theorem sum_range_pow_eq (c : F) (hc : c ^ n = 1) :
    ∑ j ∈ range n, c ^ j = if c = 1 then (n : F) else 0 := by
  split_ifs with h
  · simp [h]
  · have : (∑ j ∈ range n, c ^ j) * (c - 1) = 0 := by rw [geom_sum_mul, hc, sub_self]
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h)

theorem proj_of_mem_eig (hω : IsPrimitiveRoot ω n) {a : Fin n} {y : L} (hy : y ∈ Eig σ ω a)
    (i : Fin n) : proj σ ω i y = if i = a then y else 0 := by
  have hn : (n : F) ≠ 0 := (hω.neZero').out
  have hω0 : ω ≠ 0 := hω.ne_zero (NeZero.ne n)
  rw [proj_apply]
  simp_rw [pow_apply_of_mem_eig hy, smul_smul, ← Finset.sum_smul, ← mul_pow]
  set c := ω⁻¹ ^ (i : ℕ) * ω ^ (a : ℕ) with hcdef
  have hc : c ^ n = 1 := by
    rw [hcdef, mul_pow, ← pow_mul, ← pow_mul, mul_comm (i : ℕ), mul_comm (a : ℕ), pow_mul,
      pow_mul, inv_pow, hω.pow_eq_one, inv_one, one_pow, one_pow, one_mul]
  rw [sum_range_pow_eq c hc]
  have hiff : c = 1 ↔ i = a := by
    rw [hcdef, inv_pow, inv_mul_eq_one₀ (pow_ne_zero _ hω0)]
    constructor
    · intro h
      exact Fin.ext (hω.pow_inj i.isLt a.isLt h)
    · rintro rfl
      rfl
  by_cases h : i = a
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, zero_smul, smul_zero]

theorem proj_mem_eig (hω : IsPrimitiveRoot ω n) (hσ : σ.toLinearMap ^ n = 1) (i : Fin n)
    (x : L) : proj σ ω i x ∈ Eig σ ω i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel NeZero.one_le).symm⟩
  have hω0 : ω ≠ 0 := hω.ne_zero (NeZero.ne _)
  simp only [Eig, Set.mem_ofPred_eq]
  rw [proj_apply]
  set ζ := ω⁻¹ ^ (i : ℕ) with hζ
  have hωζ : ω ^ (i : ℕ) * ζ = 1 := by
    rw [hζ, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hω0)]
  have hζn : ζ ^ (m + 1) = 1 := by
    rw [hζ, ← pow_mul, mul_comm, pow_mul, inv_pow, hω.pow_eq_one, inv_one, one_pow]
  have hζm : ζ ^ m = ω ^ (i : ℕ) := by
    calc ζ ^ m = ζ ^ m * (ω ^ (i : ℕ) * ζ) := by rw [hωζ, mul_one]
      _ = ζ ^ (m + 1) * ω ^ (i : ℕ) := by ring
      _ = ω ^ (i : ℕ) := by rw [hζn, one_mul]
  have hσx : (σ.toLinearMap ^ (m + 1)) x = x := by rw [hσ, Module.End.one_apply]
  have hl : ∀ j, σ ((σ.toLinearMap ^ j) x) = (σ.toLinearMap ^ (j + 1)) x := by
    intro j
    rw [pow_succ', Module.End.mul_apply, LieHom.coe_toLinearMap]
  have key : σ (∑ j ∈ range (m + 1), ζ ^ j • (σ.toLinearMap ^ j) x) =
      ω ^ (i : ℕ) • ∑ j ∈ range (m + 1), ζ ^ j • (σ.toLinearMap ^ j) x := by
    rw [map_sum]
    simp_rw [map_smul, hl]
    rw [Finset.sum_range_succ, Finset.sum_range_succ', hσx, pow_zero, pow_zero, one_smul,
      Module.End.one_apply, smul_add, hζm]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, pow_succ ζ j, ← mul_assoc, mul_comm (ω ^ (i : ℕ)) (ζ ^ j), mul_assoc, hωζ,
      mul_one]
  rw [map_smul, key]
  exact smul_comm _ _ _

theorem sum_proj (hω : IsPrimitiveRoot ω n) (x : L) :
    ∑ i : Fin n, proj σ ω i x = x := by
  have hn : (n : F) ≠ 0 := (hω.neZero').out
  simp_rw [proj_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hinner : ∀ j ∈ range n, (∑ i : Fin n, ((ω⁻¹) ^ (i : ℕ)) ^ j) =
      if j = 0 then (n : F) else 0 := by
    intro j hj
    have hrw : ∀ i : Fin n, ((ω⁻¹) ^ (i : ℕ)) ^ j = ((ω⁻¹) ^ j) ^ (i : ℕ) := by
      intro i
      rw [← pow_mul, ← pow_mul, mul_comm]
    simp_rw [hrw]
    rw [Fin.sum_univ_eq_sum_range (fun t => ((ω⁻¹) ^ j) ^ t) n]
    have hc : ((ω⁻¹) ^ j) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, inv_pow, hω.pow_eq_one, inv_one, one_pow]
    rw [sum_range_pow_eq _ hc]
    have hj' : j < n := Finset.mem_range.mp hj
    by_cases h0 : j = 0
    · simp [h0]
    · rw [ite_eq_right, ite_eq_right h0]
      intro h1
      have := (hω.inv.pow_eq_one_iff_dvd j).mp h1
      exact h0 (Nat.eq_zero_of_dvd_of_lt this hj')
  rw [Finset.sum_congr rfl fun j hj => by rw [hinner j hj]]
  simp_rw [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq' (range n) 0, ite_eq_left (Finset.mem_range.mpr (Nat.pos_of_ne_zero
    (NeZero.ne n))), pow_zero, Module.End.one_apply, smul_smul, inv_mul_cancel₀ hn, one_smul]

omit [NeZero n] in
theorem proj_mem_of_stable {M : Submodule F L} (hM : ∀ x ∈ M, σ x ∈ M) (i : Fin n) {x : L}
    (hx : x ∈ M) : proj σ ω i x ∈ M := by
  have hpow : ∀ j, (σ.toLinearMap ^ j) x ∈ M := by
    intro j
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, LieHom.coe_toLinearMap]
      exact hM _ ih
  rw [proj_apply]
  exact M.smul_mem _ (M.sum_mem fun j _ => M.smul_mem _ (hpow j))

/-- If the orbit sums of `σ` are central, so are the projections to the fixed vectors. -/
theorem proj_zero_lie (hcen : ∀ x y : L, ⁅∑ j ∈ range n, (σ.toLinearMap ^ j) x, y⁆ = 0)
    (x y : L) : ⁅proj σ ω (0 : Fin n) x, y⁆ = 0 := by
  rw [proj_apply, smul_lie]
  simp only [Fin.val_zero, pow_zero, one_pow, one_smul]
  rw [hcen, smul_zero]

/-- `σ` fixes the sum of the orbit of a vector. -/
theorem apply_sum_pow (hσ : σ.toLinearMap ^ n = 1) (x : L) :
    σ (∑ j ∈ range n, (σ.toLinearMap ^ j) x) = ∑ j ∈ range n, (σ.toLinearMap ^ j) x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel NeZero.one_le).symm⟩
  have hl : ∀ j, σ ((σ.toLinearMap ^ j) x) = (σ.toLinearMap ^ (j + 1)) x := by
    intro j
    rw [pow_succ', Module.End.mul_apply, LieHom.coe_toLinearMap]
  rw [map_sum]
  simp_rw [hl]
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j => (σ.toLinearMap ^ j) x), hσ,
    pow_zero]

theorem proj_lie_of_mem_eig (hω : IsPrimitiveRoot ω n) (hσ : σ.toLinearMap ^ n = 1) {q : Fin n}
    {y : L} (hy : y ∈ Eig σ ω q) (k : Fin n) (x : L) :
    proj σ ω k ⁅x, y⁆ = ∑ s : Fin n, if s + q = k then ⁅proj σ ω s x, y⁆ else 0 := by
  conv_lhs => rw [← sum_proj (σ := σ) hω x]
  rw [sum_lie, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [proj_of_mem_eig hω (lie_mem_eig hω (proj_mem_eig hω hσ s x) hy) k]
  by_cases h : s + q = k
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right h]

end Eigen

section Kreknin

variable (σ : L →ₗ⁅F⁆ L) {n : ℕ} [NeZero n] (ω : F)

/-- A Lie subalgebra mapped into itself by `σ`. -/
def IsStable (M : LieSubalgebra F L) : Prop := ∀ x ∈ M, σ x ∈ M

/-- The eigenvectors in `M` whose eigenvalue is `ω ^ i` with `k ≤ i < n`. -/
def gens (M : LieSubalgebra F L) (k : ℕ) : Set L :=
  {x | x ∈ M ∧ ∃ i : Fin n, k ≤ (i : ℕ) ∧ x ∈ Eig σ ω i}

/-- The Lie subalgebra generated by the eigenvectors in `M` of eigenvalue `ω ^ i`, `k ≤ i`. -/
def gen (M : LieSubalgebra F L) (k : ℕ) : LieSubalgebra F L :=
  LieSubalgebra.lieSpan F L (gens σ ω M k (n := n))

/-- The Lie subalgebra spanned by the brackets of elements of `M`. -/
def bracketStep (M : LieSubalgebra F L) : LieSubalgebra F L :=
  LieSubalgebra.lieSpan F L {z | ∃ x ∈ M, ∃ y ∈ M, ⁅x, y⁆ = z}

/-- The derived series of a Lie subalgebra, inside `L`. -/
def derived (M : LieSubalgebra F L) : ℕ → LieSubalgebra F L
  | 0 => M
  | j + 1 => bracketStep (derived M j)

variable {σ ω}

omit [NeZero n] in
theorem gen_le (M : LieSubalgebra F L) (k : ℕ) : gen σ ω M k (n := n) ≤ M :=
  LieSubalgebra.lieSpan_le.mpr fun _ hx => hx.1

theorem bracketStep_le (M : LieSubalgebra F L) : bracketStep M ≤ M :=
  LieSubalgebra.lieSpan_le.mpr (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact M.lie_mem hx hy)

theorem derived_le (M : LieSubalgebra F L) (j : ℕ) : derived M j ≤ M := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (bracketStep_le _).trans ih

theorem derived_add (M : LieSubalgebra F L) (a b : ℕ) :
    derived M (a + b) = derived (derived M a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg bracketStep ih

theorem isStable_bracketStep {M : LieSubalgebra F L} (hM : IsStable σ M) :
    IsStable σ (bracketStep M) := by
  intro z hz
  induction hz using LieSubalgebra.lieSpan_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    rw [LieHom.map_lie]
    exact LieSubalgebra.subset_lieSpan ⟨_, hM x hx, _, hM y hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact LieSubalgebra.smul_mem _ a hx
  | lie x y _ _ hx hy => rw [LieHom.map_lie]; exact LieSubalgebra.lie_mem _ hx hy

theorem isStable_derived {M : LieSubalgebra F L} (hM : IsStable σ M) (j : ℕ) :
    IsStable σ (derived M j) := by
  induction j with
  | zero => exact hM
  | succ j ih => exact isStable_bracketStep ih

theorem fin_arith {s q : Fin n} {k : ℕ} (hk : k < n) (hsq : s + q = (k : Fin n))
    (hq : k ≤ (q : ℕ)) (hs : s ≠ 0) : k + 1 ≤ (s : ℕ) ∧ k + 1 ≤ (q : ℕ) := by
  have h := congrArg Fin.val hsq
  rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hk] at h
  have hs0 : (s : ℕ) ≠ 0 := by
    intro h0
    exact hs (Fin.ext (by rw [h0, Fin.val_zero]))
  have := s.isLt
  have := q.isLt
  rcases lt_or_ge ((s : ℕ) + q) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- **Kreknin's key step.** The degree-`k` part of a bracket of two elements generated by the
eigenvectors of degree at least `k` is generated by the eigenvectors of degree at least `k + 1`. -/
theorem proj_lie_mem_gen (hω : IsPrimitiveRoot ω n) (hσ : σ.toLinearMap ^ n = 1)
    (hcen : ∀ x y : L, ⁅∑ j ∈ range n, (σ.toLinearMap ^ j) x, y⁆ = 0) {M : LieSubalgebra F L}
    (hM : IsStable σ M) {k : ℕ} (hk : k < n) {x y : L} (hx : x ∈ gen σ ω M k (n := n)) (hy : y ∈ gen σ ω M k (n := n)) :
    proj σ ω (k : Fin n) ⁅x, y⁆ ∈ gen σ ω M (k + 1) (n := n) := by
  revert x
  induction hy using LieSubalgebra.lieSpan_induction with
  | mem y hy =>
    intro x hx
    obtain ⟨hyM, q, hqk, hyq⟩ := hy
    rw [proj_lie_of_mem_eig hω hσ hyq]
    refine (gen σ ω M (k + 1)).toSubmodule.sum_mem fun s _ => ?_
    by_cases hsq : s + q = (k : Fin n)
    · rw [ite_eq_left hsq]
      by_cases hs : s = 0
      · subst hs
        rw [proj_zero_lie hcen]
        exact zero_mem _
      · obtain ⟨h1, h2⟩ := fin_arith hk hsq hqk hs
        apply LieSubalgebra.lie_mem
        · apply LieSubalgebra.subset_lieSpan
          exact ⟨proj_mem_of_stable (M := M.toSubmodule) hM s (gen_le M k hx), s, h1,
            proj_mem_eig hω hσ s x⟩
        · exact LieSubalgebra.subset_lieSpan ⟨hyM, q, h2, hyq⟩
    · rw [ite_eq_right hsq]
      exact zero_mem _
  | zero =>
    intro x _
    rw [lie_zero, map_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    intro x hx
    rw [lie_add, map_add]
    exact add_mem (hy hx) (hz hx)
  | smul a y _ hy =>
    intro x hx
    rw [lie_smul, map_smul]
    exact LieSubalgebra.smul_mem _ a (hy hx)
  | lie y z hyA hzA hy hz =>
    intro x hx
    rw [leibniz_lie, map_add]
    refine add_mem (hz (LieSubalgebra.lie_mem _ hx hyA)) ?_
    rw [← lie_skew, map_neg]
    exact neg_mem (hy (LieSubalgebra.lie_mem _ hx hzA))

/-- A bracket of two elements of a `σ`-stable subalgebra `M` is generated by the
eigenvectors in `M` of nontrivial eigenvalue. -/
theorem lie_mem_gen_one (hω : IsPrimitiveRoot ω n) (hσ : σ.toLinearMap ^ n = 1)
    (hcen : ∀ x y : L, ⁅∑ j ∈ range n, (σ.toLinearMap ^ j) x, y⁆ = 0) {M : LieSubalgebra F L}
    (hM : IsStable σ M) {x y : L} (hx : x ∈ M) (hy : y ∈ M) :
    ⁅x, y⁆ ∈ gen σ ω M 1 (n := n) := by
  have hmem : ∀ i : Fin n, i ≠ 0 → ∀ {z : L}, z ∈ M → proj σ ω i z ∈ gen σ ω M 1 (n := n) := by
    intro i hi z hz
    apply LieSubalgebra.subset_lieSpan
    refine ⟨proj_mem_of_stable (M := M.toSubmodule) hM i hz, i, ?_, proj_mem_eig hω hσ i z⟩
    have : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext (by rw [h0, Fin.val_zero]))
    omega
  rw [← sum_proj (σ := σ) hω x, sum_lie]
  refine (gen σ ω M 1).toSubmodule.sum_mem fun s _ => ?_
  by_cases hs : s = 0
  · subst hs
    rw [proj_zero_lie hcen]
    exact zero_mem _
  · rw [← sum_proj (σ := σ) hω y, lie_sum]
    refine (gen σ ω M 1).toSubmodule.sum_mem fun t _ => ?_
    by_cases ht : t = 0
    · subst ht
      rw [← lie_skew, proj_zero_lie hcen, neg_zero]
      exact zero_mem _
    · exact LieSubalgebra.lie_mem _ (hmem s hs hx) (hmem t ht hy)

theorem bracketStep_le_gen_one (hω : IsPrimitiveRoot ω n) (hσ : σ.toLinearMap ^ n = 1)
    (hcen : ∀ x y : L, ⁅∑ j ∈ range n, (σ.toLinearMap ^ j) x, y⁆ = 0) {M : LieSubalgebra F L}
    (hM : IsStable σ M) : bracketStep M ≤ gen σ ω M 1 (n := n) :=
  LieSubalgebra.lieSpan_le.mpr (by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact lie_mem_gen_one hω hσ hcen hM hx hy)

theorem derived_le_gen (hω : IsPrimitiveRoot ω n) (hσ : σ.toLinearMap ^ n = 1)
    (hcen : ∀ x y : L, ⁅∑ j ∈ range n, (σ.toLinearMap ^ j) x, y⁆ = 0) :
    ∀ k, k < n → ∀ M : LieSubalgebra F L, IsStable σ M →
      derived M (2 ^ (k + 1) - 1) ≤ gen σ ω M (k + 1) (n := n) := by
  intro k
  induction k with
  | zero =>
    intro _ M hM
    have h1 : (2 : ℕ) ^ (0 + 1) - 1 = 1 := by norm_num
    rw [h1]
    exact bracketStep_le_gen_one hω hσ hcen hM
  | succ k ih =>
    intro hk M hM
    have hk' : k < n := by omega
    set M' := derived M (2 ^ (k + 1)) with hM'
    have hM'stable : IsStable σ M' := isStable_derived hM _
    -- the degree `k + 1` part of `M'`
    have hdeg : ∀ z ∈ M', proj σ ω ((k + 1 : ℕ) : Fin n) z ∈ gen σ ω M (k + 1 + 1) (n := n) := by
      have hsplit : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 :=
        (Nat.sub_add_cancel Nat.one_le_two_pow).symm
      have hle : derived M (2 ^ (k + 1) - 1) ≤ gen σ ω M (k + 1) (n := n) := ih hk' M hM
      intro z hz
      rw [hM', hsplit] at hz
      change z ∈ bracketStep (derived M (2 ^ (k + 1) - 1)) at hz
      induction hz using LieSubalgebra.lieSpan_induction with
      | mem z hz =>
        obtain ⟨x, hx, y, hy, rfl⟩ := hz
        exact proj_lie_mem_gen hω hσ hcen hM hk (hle hx) (hle hy)
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a x _ hx => rw [map_smul]; exact LieSubalgebra.smul_mem _ a hx
      | lie x y hxA hyA _ _ =>
        exact proj_lie_mem_gen hω hσ hcen hM hk (hle (bracketStep_le _ hxA))
          (hle (bracketStep_le _ hyA))
    have hstep : derived M (2 ^ (k + 1 + 1) - 1) = derived M' (2 ^ (k + 1) - 1) := by
      rw [hM', ← derived_add]
      congr 1
      have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      omega
    rw [hstep]
    refine (ih hk' M' hM'stable).trans ?_
    rw [gen, LieSubalgebra.lieSpan_le]
    rintro z ⟨hzM', i, hi, hzi⟩
    rcases Nat.lt_or_ge (k + 1) (i : ℕ) with hlt | hge
    · exact LieSubalgebra.subset_lieSpan ⟨derived_le M _ hzM', i, hlt, hzi⟩
    · have hieq : i = ((k + 1 : ℕ) : Fin n) := by
        apply Fin.ext
        rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]
        omega
      have hz : proj σ ω ((k + 1 : ℕ) : Fin n) z = z := by
        rw [proj_of_mem_eig hω hzi, ite_eq_left hieq.symm]
      rw [← hz]
      exact hdeg z hzM'

theorem derivedSeries_le_derived (j : ℕ) :
    ∀ x ∈ derivedSeries F L j, x ∈ derived (⊤ : LieSubalgebra F L) j := by
  induction j with
  | zero => intro x _; trivial
  | succ j ih =>
    intro x hx
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def] at hx
    have hx' : x ∈ LieSubmodule.toSubmodule ⁅derivedSeries F L j, derivedSeries F L j⁆ := hx
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx'
    refine (Submodule.span_le.mpr ?_) hx'
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact LieSubalgebra.subset_lieSpan ⟨a, ih a ha, b, ih b hb, rfl⟩

/-- **Kreknin's theorem**, eigenspace form, with the derived length bound `2 ^ n - 1`. -/
theorem derivedSeries_eq_bot (hω : IsPrimitiveRoot ω n) (hσ : σ.toLinearMap ^ n = 1)
    (hcen : ∀ x y : L, ⁅∑ j ∈ range n, (σ.toLinearMap ^ j) x, y⁆ = 0) :
    derivedSeries F L (2 ^ n - 1) = ⊥ := by
  have hn : n - 1 < n := Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) one_pos
  have hle := derived_le_gen hω hσ hcen (n - 1) hn ⊤ (fun _ _ => trivial)
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel NeZero.one_le
  rw [hn1] at hle
  have hempty : gens σ ω (⊤ : LieSubalgebra F L) n (n := n) = ∅ := by
    ext x
    simp only [gens, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_exists]
    intro _ i hi _
    have := i.isLt
    omega
  rw [gen, hempty, LieSubalgebra.span_empty] at hle
  rw [eq_bot_iff]
  intro x hx
  have := hle (derivedSeries_le_derived _ x hx)
  rw [LieSubalgebra.mem_bot] at this
  rw [this]
  exact zero_mem _

/-- **Kreknin's theorem**, eigenspace form: let `L` be a Lie algebra over a field with a
primitive `n`-th root of unity, and `σ` an endomorphism of `L` with `σ ^ n = 1` such that the
orbit sums `∑ⱼ σʲ x` are central. Then `L` is solvable. -/
theorem isSolvable (hω : IsPrimitiveRoot ω n) (hσ : σ.toLinearMap ^ n = 1)
    (hcen : ∀ x y : L, ⁅∑ j ∈ range n, (σ.toLinearMap ^ j) x, y⁆ = 0) : IsSolvable L :=
  (LieAlgebra.isSolvable_iff F L).mpr ⟨_, derivedSeries_eq_bot hω hσ hcen⟩

/-- **Kreknin's theorem**, eigenspace form, for central fixed vectors. -/
theorem isSolvable_of_fixed_central (hω : IsPrimitiveRoot ω n) (hσ : σ.toLinearMap ^ n = 1)
    (hfix : ∀ x, σ x = x → ∀ y : L, ⁅x, y⁆ = 0) : IsSolvable L :=
  isSolvable hω hσ fun x y => hfix _ (apply_sum_pow hσ x) y

end Kreknin

end Kreknin

end Langlands.Algebra
