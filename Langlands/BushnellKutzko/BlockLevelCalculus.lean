import Langlands.BushnellKutzko.UnitFiltration
import Langlands.BushnellKutzko.AffinePermutationWord

/-! # Block gradings of a lattice chain and the levels of block endomorphisms -/

noncomputable section

namespace Langlands.BushnellKutzko

open AffinePerm
open scoped Pointwise

universe uO uK uV

variable {O : Type uO} {K : Type uK} {V : Type uV} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]

/-- A block grading of period `e` of a lattice chain `(L_s)`: orthogonal idempotents `ε_t`,
indexed by `t ∈ ℤ` modulo `e`, with sum `1`, preserving every lattice of the chain, such that
the component `ε_t L_s` only drops at the levels `s ≡ t (mod e)`:
`ε_t L_s ⊆ L_{s+1}` for `s ≢ t`. -/
structure BlockGrading (𝓛 : LatticeChain O K V) (e : ℕ) where
  /-- The idempotent of the block of index `t` modulo `e`. -/
  ε : ℤ → Module.End K V
  periodic : ∀ t : ℤ, ε (t + e) = ε t
  idem : ∀ t : ℤ, ε t * ε t = ε t
  orth : ∀ s t : ℤ, ¬ (e : ℤ) ∣ s - t → ε s * ε t = 0
  sum_eq : ∑ t ∈ Finset.range e, ε (t : ℤ) = 1
  mem_lattice : ∀ (t s : ℤ) (v : V), v ∈ 𝓛.lattice s → ε t v ∈ 𝓛.lattice s
  jump : ∀ (t s : ℤ) (v : V), ¬ (e : ℤ) ∣ s - t → v ∈ 𝓛.lattice s → ε t v ∈ 𝓛.lattice (s + 1)

namespace BlockGrading

variable {𝓛 : LatticeChain O K V} {e : ℕ} (g : BlockGrading 𝓛 e)

theorem eps_add_mul (t q : ℤ) : g.ε (t + e * q) = g.ε t := by
  have hnat : ∀ (n : ℕ) (s : ℤ), g.ε (s + e * n) = g.ε s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [show s + (e : ℤ) * ((n + 1 : ℕ) : ℤ) = (s + e * n) + e by push_cast; ring,
        g.periodic, ih]
  obtain ⟨n, rfl | rfl⟩ := q.eq_nat_or_neg
  · exact hnat n t
  · have h := hnat n (t + e * (-(n : ℤ)))
    rw [show t + (e : ℤ) * (-(n : ℤ)) + e * n = t by ring] at h
    exact h.symm

theorem eps_congr {s t : ℤ} (h : (e : ℤ) ∣ s - t) : g.ε s = g.ε t := by
  obtain ⟨q, hq⟩ := h
  rw [show s = t + e * q by linarith, g.eps_add_mul]

theorem eps_apply_eps (t : ℤ) (v : V) : g.ε t (g.ε t v) = g.ε t v := by
  rw [← Module.End.mul_apply, g.idem]

theorem eps_mem_of_forall (t : ℤ) : ∀ (n : ℕ) (s : ℤ) (v : V),
    (∀ r, s ≤ r → r < s + n → ¬ (e : ℤ) ∣ r - t) → v ∈ 𝓛.lattice s →
      g.ε t v ∈ 𝓛.lattice (s + n) := by
  intro n
  induction n with
  | zero =>
    intro s v _ hv
    simpa using g.mem_lattice t s v hv
  | succ n ih =>
    intro s v h hv
    have h1 := ih s v (fun r hr hr' => h r hr (by push_cast; omega)) hv
    have h2 := g.jump t (s + n) _ (h (s + n) (by omega) (by push_cast; omega)) h1
    rw [g.eps_apply_eps] at h2
    rw [show s + ((n + 1 : ℕ) : ℤ) = s + n + 1 by push_cast; ring]
    exact h2

/-- For `0 < e`, the component `ε_t L_s` lies in the first lattice of level `≥ s` congruent
to `t`. -/
theorem eps_mem_emod (he : 0 < e) (t s : ℤ) (v : V) (hv : v ∈ 𝓛.lattice s) :
    g.ε t v ∈ 𝓛.lattice (s + (t - s) % e) := by
  have h0 : 0 ≤ (t - s) % (e : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : (t - s) % (e : ℤ) < e := Int.emod_lt_of_pos _ (by omega)
  have key := g.eps_mem_of_forall t ((t - s) % (e : ℤ)).toNat s v ?_ hv
  · rwa [Int.toNat_of_nonneg h0] at key
  · intro r hr hr' hdvd
    rw [Int.toNat_of_nonneg h0] at hr'
    have hdec := Int.emod_add_mul_ediv (t - s) e
    have hd2 : (e : ℤ) ∣ (t - s) % e - (r - s) := by
      have : (t - s) % (e : ℤ) - (r - s) = -(r - t) - e * ((t - s) / e) := by linarith
      rw [this]
      exact dvd_sub (dvd_neg.mpr hdvd) (dvd_mul_right _ _)
    have := Int.le_of_dvd (by omega) hd2
    omega

/-- `x` is a block endomorphism from the block of `a` to the block of `b` that maps the lattice
of level `a + e c` into the lattice of level `b + e c`, for every `c`. -/
structure IsLev (a b : ℤ) (x : Module.End K V) : Prop where
  left : g.ε b * x = x
  right : x * g.ε a = x
  maps : ∀ (c : ℤ) (v : V), v ∈ 𝓛.lattice (a + e * c) → x v ∈ 𝓛.lattice (b + e * c)

variable {g}

theorem IsLev.mem_endFiltration (he : 0 < e) {a b : ℤ} {x : Module.End K V}
    (h : g.IsLev a b x) : x ∈ 𝓛.endFiltration (b - a) := by
  intro i v hv
  have h1 := g.eps_mem_emod he a i v hv
  have hdec := Int.emod_add_mul_ediv (a - i) e
  have h2 := h.maps (-((a - i) / e)) (g.ε a v)
    (by rwa [show a + (e : ℤ) * -((a - i) / e) = i + (a - i) % e by linarith])
  have hx : x (g.ε a v) = x v := by rw [← Module.End.mul_apply, h.right]
  rw [hx] at h2
  have h0 : 0 ≤ (a - i) % (e : ℤ) := Int.emod_nonneg _ (by omega)
  exact 𝓛.antitone (by linarith) h2

variable (g) in
/-- For `0 < e`, the block of an element of `𝔓^d` from the block of `a` to the block of `b` has
the first level `≥ a + d` congruent to `b`. -/
theorem isLev_of_mem_endFiltration (he : 0 < e) {d : ℤ} {x : Module.End K V}
    (hx : x ∈ 𝓛.endFiltration d) (a b : ℤ) :
    g.IsLev a (a + d + (b - (a + d)) % e) (g.ε b * x * g.ε a) := by
  have hb : g.ε (a + d + (b - (a + d)) % e) = g.ε b := g.eps_congr (by
    have hdec := Int.emod_add_mul_ediv (b - (a + d)) e
    exact ⟨-((b - (a + d)) / e), by linarith⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [hb, ← mul_assoc, ← mul_assoc, g.idem]
  · rw [mul_assoc, g.idem]
  · intro c v hv
    have h1 := g.mem_lattice a _ v hv
    have h2 := hx _ _ h1
    have h3 := g.eps_mem_emod he b _ _ h2
    have hmod : (b - (a + e * c + d)) % (e : ℤ) = (b - (a + d)) % e := by
      rw [show b - (a + (e : ℤ) * c + d) = (b - (a + d)) + e * (-c) by ring,
        Int.add_mul_emod_self_left]
    rw [hmod] at h3
    rw [show a + d + (b - (a + d)) % (e : ℤ) + e * c = a + e * c + d + (b - (a + d)) % e by ring]
    exact h3

theorem IsLev.mul {a b c : ℤ} {x y : Module.End K V} (hx : g.IsLev a b x)
    (hy : g.IsLev b c y) : g.IsLev a c (y * x) :=
  ⟨by rw [← mul_assoc, hy.left], by rw [mul_assoc, hx.right],
    fun q v hv => hy.maps q _ (hx.maps q v hv)⟩

theorem IsLev.neg {a b : ℤ} {x : Module.End K V} (hx : g.IsLev a b x) : g.IsLev a b (-x) :=
  ⟨by rw [mul_neg, hx.left], by rw [neg_mul, hx.right],
    fun q v hv => by simpa using neg_mem (hx.maps q v hv)⟩

theorem IsLev.shift {a b : ℤ} {x : Module.End K V} (h : g.IsLev a b x) (q : ℤ) :
    g.IsLev (a + e * q) (b + e * q) x :=
  ⟨by rw [g.eps_add_mul]; exact h.left, by rw [g.eps_add_mul]; exact h.right, fun c v hv => by
    have := h.maps (q + c) v (by rwa [show a + (e : ℤ) * (q + c) = a + e * q + e * c by ring])
    rwa [show b + (e : ℤ) * (q + c) = b + e * q + e * c by ring] at this⟩

theorem IsLev.mono {a b b' : ℤ} {x : Module.End K V} (h : g.IsLev a b x) (hle : b' ≤ b)
    (hd : (e : ℤ) ∣ b - b') : g.IsLev a b' x :=
  ⟨by rw [← g.eps_congr hd]; exact h.left, h.right,
    fun c v hv => 𝓛.antitone (by linarith) (h.maps c v hv)⟩

variable (g) in
/-- `w` is monomial for the permutation `u`: it carries the block of `t` to the block of
`u t`, and the component of level `t` into the lattice of level `u t`. The condition is
one-sided: the results below that need the corresponding condition for `w⁻¹` and `u⁻¹` take it
as a separate hypothesis. -/
structure IsMonomial (u : Equiv.Perm ℤ) (w : (Module.End K V)ˣ) : Prop where
  comm : ∀ t : ℤ, (w : Module.End K V) * g.ε t = g.ε (u t) * w
  maps : ∀ (t : ℤ) (v : V), v ∈ 𝓛.lattice t → (w : Module.End K V) (g.ε t v) ∈ 𝓛.lattice (u t)

/-- Conjugation transports levels along an affine permutation: if `u` is an affine permutation
of period `e`, `w` is monomial for `u` and `w⁻¹` is monomial for `u⁻¹`, then `w x w⁻¹` has level
`u a → u b` whenever `x` has level `a → b`. -/
theorem IsLev.conj {a b : ℤ} {x : Module.End K V} (h : g.IsLev a b x) {u : Equiv.Perm ℤ}
    (hu : u ∈ affinePerm e) {w : (Module.End K V)ˣ} (hw : g.IsMonomial u w)
    (hw' : g.IsMonomial u⁻¹ w⁻¹) :
    g.IsLev (u a) (u b) ((w : Module.End K V) * x * (↑w⁻¹ : Module.End K V)) := by
  have hR : (w : Module.End K V) * x * (↑w⁻¹ : Module.End K V) * g.ε (u a) =
      (w : Module.End K V) * x * (↑w⁻¹ : Module.End K V) := by
    have := hw'.comm (u a)
    rw [show u⁻¹ (u a) = a from u.symm_apply_apply a] at this
    rw [mul_assoc, this, ← mul_assoc, mul_assoc (w : Module.End K V) x, h.right]
  refine ⟨?_, hR, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, ← hw.comm, mul_assoc (w : Module.End K V) (g.ε b), h.left]
  · intro c v hv
    have h1 := hw'.maps (u a + e * c) v hv
    have hinv : u⁻¹ (u a + e * c) = a + e * c := by
      rw [← apply_add_mul hu]
      exact u.symm_apply_apply _
    rw [hinv] at h1
    have h2 := h.maps c _ h1
    have h3 := hw.maps (b + e * c) _ h2
    rw [apply_add_mul hu] at h3
    have e1 : g.ε (b + e * c) (x ((↑w⁻¹ : Module.End K V) (g.ε (u a + e * c) v))) =
        x ((↑w⁻¹ : Module.End K V) (g.ε (u a + e * c) v)) := by
      rw [g.eps_add_mul, ← Module.End.mul_apply, h.left]
    rw [e1] at h3
    have e2 : ((w : Module.End K V) * x * (↑w⁻¹ : Module.End K V)) v =
        (w : Module.End K V) (x ((↑w⁻¹ : Module.End K V) (g.ε (u a + e * c) v))) := by
      conv_lhs => rw [← hR, ← g.eps_add_mul (u a) c]
      rfl
    rw [e2]
    exact h3

theorem IsLev.mem_one (he : 0 < e) {a b : ℤ} {x : Module.End K V} (h : g.IsLev a b x)
    (hab : a < b) : x ∈ 𝓛.endFiltration 1 :=
  𝓛.endFiltration_antitone (by omega) (h.mem_endFiltration he)

end BlockGrading

namespace LatticeChain

variable (𝓛 : LatticeChain O K V)

/-- A unit `w` with `w - 1 ∈ 𝔓^n`, `n ≥ 1`, lies in `U^n(𝔄)`. -/
theorem mem_unitFiltration_of_sub_mem {n : ℕ} (hn : 1 ≤ n) {w : (Module.End K V)ˣ}
    (h : (w : Module.End K V) - 1 ∈ 𝓛.endFiltration n) : w ∈ 𝓛.unitFiltration n := by
  obtain ⟨g', hg', hval⟩ := 𝓛.exists_mem_unitFiltration hn h
  have : g' = w := Units.ext (by rw [hval]; abel)
  rwa [this] at hg'

/-- `U(𝔄)` normalizes `U^n(𝔄)`. -/
theorem conj_mem_unitFiltration_of_mem {n : ℕ} {a k : (Module.End K V)ˣ}
    (ha : a ∈ 𝓛.unitFiltration 0) (hk : k ∈ 𝓛.unitFiltration n) :
    a * k * a⁻¹ ∈ 𝓛.unitFiltration n := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Units.val_mul]
    exact mul_mem (mul_mem ha.1 hk.1) ha.2.1
  · rw [mul_inv_rev, mul_inv_rev, inv_inv]
    simp only [Units.val_mul]
    exact mul_mem ha.1 (mul_mem hk.2.1 ha.2.1)
  · have h : ((a * k * a⁻¹ : (Module.End K V)ˣ) : Module.End K V) - 1 =
        (a : Module.End K V) * ((k : Module.End K V) - 1) * (↑a⁻¹ : Module.End K V) := by
      simp only [Units.val_mul]
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [h]
    have := 𝓛.mul_mem_endFiltration (𝓛.mul_mem_endFiltration (m := 0) ha.1 hk.2.2) (n := 0)
      ha.2.1
    simpa using this

/-- The group `(D ∩ U(𝔄)) · U¹(𝔄)` for a subgroup `D` of `Aut_K(V)`. -/
def unitProduct (D : Subgroup (Module.End K V)ˣ) : Subgroup (Module.End K V)ˣ where
  carrier := {h | ∃ u ∈ D, u ∈ 𝓛.unitFiltration 0 ∧ u⁻¹ * h ∈ 𝓛.unitFiltration 1}
  one_mem' := ⟨1, one_mem _, one_mem _, by simp⟩
  mul_mem' := by
    rintro a b ⟨u, hu, hu0, hua⟩ ⟨w, hw, hw0, hwb⟩
    refine ⟨u * w, mul_mem hu hw, mul_mem hu0 hw0, ?_⟩
    have : (u * w)⁻¹ * (a * b) = (w⁻¹ * (u⁻¹ * a) * (w⁻¹)⁻¹) * (w⁻¹ * b) := by group
    rw [this]
    exact mul_mem (𝓛.conj_mem_unitFiltration_of_mem (inv_mem hw0) hua) hwb
  inv_mem' := by
    rintro a ⟨u, hu, hu0, hua⟩
    refine ⟨u⁻¹, inv_mem hu, inv_mem hu0, ?_⟩
    have : (u⁻¹)⁻¹ * a⁻¹ = u * (u⁻¹ * a)⁻¹ * u⁻¹ := by group
    rw [this]
    exact 𝓛.conj_mem_unitFiltration_of_mem hu0 (inv_mem hua)

theorem mem_unitProduct {D : Subgroup (Module.End K V)ˣ} {h : (Module.End K V)ˣ} :
    h ∈ 𝓛.unitProduct D ↔ ∃ u ∈ D, u ∈ 𝓛.unitFiltration 0 ∧ u⁻¹ * h ∈ 𝓛.unitFiltration 1 :=
  Iff.rfl

theorem mem_unitProduct_of_mem {D : Subgroup (Module.End K V)ˣ} {u : (Module.End K V)ˣ}
    (hu : u ∈ D) (hu0 : u ∈ 𝓛.unitFiltration 0) : u ∈ 𝓛.unitProduct D :=
  ⟨u, hu, hu0, by simp⟩

theorem unitFiltration_one_le_unitProduct (D : Subgroup (Module.End K V)ˣ) :
    𝓛.unitFiltration 1 ≤ 𝓛.unitProduct D :=
  fun k hk => ⟨1, one_mem _, one_mem _, by simpa using hk⟩

end LatticeChain

namespace BlockGrading

variable {𝓛 : LatticeChain O K V} {e : ℕ} {g : BlockGrading 𝓛 e}

theorem adjSwap_inv (e : ℕ) (i : ℤ) : (adjSwap e i)⁻¹ = adjSwap e i :=
  inv_eq_of_mul_eq_one_left (adjSwap_mul_self e i)

theorem not_dvd_sub_of_lt {e r t : ℕ} (hr : r < e) (ht : t < e) (hne : r ≠ t) :
    ¬ (e : ℤ) ∣ (r : ℤ) - t := by
  intro h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h' : (e : ℤ) ∣ (t : ℤ) - r := by
      have := dvd_neg.mpr h
      rwa [neg_sub] at this
    have := Int.le_of_dvd (by omega) h'
    omega
  · have := Int.le_of_dvd (by omega) h
    omega

/-- Let `0 < e`, let `u` be an affine permutation of period `e` with `u i < u (i + 1)`, and let
`v` be monomial for `u` with `v⁻¹` monomial for `u⁻¹`. If `x - 1` has level `i → i + 1`, then
`v x v⁻¹ ∈ U¹(𝔄)`. -/
theorem conj_mem_unitFiltration_one (he : 0 < e) {i : ℤ} {x : (Module.End K V)ˣ}
    (hx : g.IsLev i (i + 1) ((x : Module.End K V) - 1)) {u : Equiv.Perm ℤ}
    (hu : u ∈ affinePerm e) {v : (Module.End K V)ˣ} (hv : g.IsMonomial u v)
    (hv' : g.IsMonomial u⁻¹ v⁻¹) (hasc : u i < u (i + 1)) :
    v * x * v⁻¹ ∈ 𝓛.unitFiltration 1 := by
  apply 𝓛.mem_unitFiltration_of_sub_mem le_rfl
  have h2 : ((v * x * v⁻¹ : (Module.End K V)ˣ) : Module.End K V) - 1 =
      (v : Module.End K V) * ((x : Module.End K V) - 1) * (↑v⁻¹ : Module.End K V) := by
    simp only [Units.val_mul]
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [h2, Nat.cast_one]
  exact (hx.conj hu hv hv').mem_one he hasc

/-- Let `2 ≤ e` and let `s` be monomial for the adjacent exchange at `i`, with `s⁻¹` monomial
for its inverse. Then `s⁻¹ y s ∈ 𝔓` for every `y` of level `a → b` with `a < b`, unless the
block is the one from `i` to `i + 1` (`a ≡ i (mod e)` and `b = a + 1`). -/
theorem conj_swap_mem (he : 2 ≤ e) {i : ℤ} {s : (Module.End K V)ˣ}
    (hs : g.IsMonomial (adjSwap e i) s) (hs' : g.IsMonomial (adjSwap e i)⁻¹ s⁻¹)
    {a b : ℤ} {y : Module.End K V} (hy : g.IsLev a b y) (hab : a < b)
    (hne : ¬ ((e : ℤ) ∣ a - i ∧ b = a + 1)) :
    (↑s⁻¹ : Module.End K V) * y * (s : Module.End K V) ∈ 𝓛.endFiltration 1 := by
  have hσ := adjSwap_inv e i
  have hm1 : g.IsMonomial (adjSwap e i) s⁻¹ := by rw [hσ] at hs'; exact hs'
  have hm2 : g.IsMonomial (adjSwap e i)⁻¹ (s⁻¹)⁻¹ := by rw [hσ, inv_inv]; exact hs
  have h := hy.conj (adjSwap_mem e i) hm1 hm2
  rw [inv_inv] at h
  exact h.mem_one (by omega) (adjSwap_lt_of_lt he hab hne)

/-- Let `2 ≤ e` and let `s` be monomial for the adjacent exchange at `i`, with `s⁻¹` monomial
for its inverse. Then `s⁻¹ y s ∈ 𝔄` for every `y ∈ 𝔄` that commutes with all the idempotents
`ε_t`. -/
theorem conj_swap_mem_order (he : 2 ≤ e) {i : ℤ} {s : (Module.End K V)ˣ}
    (hs : g.IsMonomial (adjSwap e i) s) (hs' : g.IsMonomial (adjSwap e i)⁻¹ s⁻¹)
    {y : Module.End K V} (hy : y ∈ 𝓛.order) (hc : ∀ t : ℤ, y * g.ε t = g.ε t * y) :
    (↑s⁻¹ : Module.End K V) * y * (s : Module.End K V) ∈ 𝓛.order := by
  have he0 : 0 < e := by omega
  have hσ := adjSwap_inv e i
  have hm1 : g.IsMonomial (adjSwap e i) s⁻¹ := by rw [hσ] at hs'; exact hs'
  have hm2 : g.IsMonomial (adjSwap e i)⁻¹ (s⁻¹)⁻¹ := by rw [hσ, inv_inv]; exact hs
  have hdec : y = ∑ t ∈ Finset.range e, g.ε t * y * g.ε t := by
    calc y = (∑ t ∈ Finset.range e, g.ε (t : ℤ)) * y := by rw [g.sum_eq, one_mul]
      _ = ∑ t ∈ Finset.range e, g.ε t * y * g.ε t := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [mul_assoc, hc, ← mul_assoc, g.idem]
  have hsum : (↑s⁻¹ : Module.End K V) * y * (s : Module.End K V) =
      ∑ t ∈ Finset.range e, (↑s⁻¹ : Module.End K V) * (g.ε t * y * g.ε t) * s := by
    conv_lhs => rw [hdec]
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hsum]
  refine Subalgebra.sum_mem _ fun t _ => ?_
  have hlev := g.isLev_of_mem_endFiltration he0 (d := 0) hy (t : ℤ) (t : ℤ)
  rw [show (t : ℤ) + 0 + ((t : ℤ) - ((t : ℤ) + 0)) % (e : ℤ) = t by simp] at hlev
  have h := hlev.conj (adjSwap_mem e i) hm1 hm2
  rw [inv_inv] at h
  have := h.mem_endFiltration he0
  rwa [sub_self] at this

/-- **Root decomposition of `U¹(𝔄)`.** Let `2 ≤ e` and let `s` be monomial for the adjacent
exchange at `i`, with `s⁻¹` monomial for its inverse. Then every `k ∈ U¹(𝔄)` is `x k'` with
`x - 1` of level `i → i + 1` and `k' ∈ U¹(𝔄) ∩ s U¹(𝔄) s⁻¹`. -/
theorem exists_swap_decomposition (he : 2 ≤ e) {i : ℤ} {s : (Module.End K V)ˣ}
    (hs : g.IsMonomial (adjSwap e i) s) (hs' : g.IsMonomial (adjSwap e i)⁻¹ s⁻¹)
    {k : (Module.End K V)ˣ} (hk : k ∈ 𝓛.unitFiltration 1) :
    ∃ x k' : (Module.End K V)ˣ, g.IsLev i (i + 1) ((x : Module.End K V) - 1) ∧
      k' ∈ 𝓛.unitFiltration 1 ∧ s⁻¹ * k' * s ∈ 𝓛.unitFiltration 1 ∧ k = x * k' := by
  have he0 : 0 < e := by omega
  have h1 := not_dvd_one he
  obtain ⟨p, hp⟩ : ∃ p : Module.End K V, p = (k : Module.End K V) - 1 := ⟨_, rfl⟩
  have hp1 : p ∈ 𝓛.endFiltration 1 := by rw [hp]; exact_mod_cast hk.2.2
  obtain ⟨n, hn⟩ : ∃ n : Module.End K V, n = g.ε (i + 1) * p * g.ε i := ⟨_, rfl⟩
  have hnlev : g.IsLev i (i + 1) n := by
    have := g.isLev_of_mem_endFiltration he0 hp1 i (i + 1)
    rw [show i + 1 + (i + 1 - (i + 1)) % (e : ℤ) = i + 1 by simp] at this
    rwa [hn]
  have hn1 : n ∈ 𝓛.endFiltration 1 := hnlev.mem_one he0 (by omega)
  obtain ⟨x, hxU, hxval⟩ := 𝓛.exists_mem_unitFiltration (n := 1) le_rfl (by exact_mod_cast hn1)
  have hxlev : g.IsLev i (i + 1) ((x : Module.End K V) - 1) := by
    rw [hxval, add_sub_cancel_left]; exact hnlev
  have hnn : n * n = 0 := by
    have h0 : g.ε i * g.ε (i + 1) = 0 := g.orth _ _ (by
      rw [show i - (i + 1) = -1 by ring, dvd_neg]; exact h1)
    calc n * n = (n * g.ε i) * (g.ε (i + 1) * n) := by rw [hnlev.right, hnlev.left]
      _ = n * (g.ε i * g.ε (i + 1)) * n := by noncomm_ring
      _ = 0 := by rw [h0]; simp
  have hxinv : ((x⁻¹ : (Module.End K V)ˣ) : Module.End K V) = 1 - n := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hxval]
    calc (1 + n) * (1 - n) = 1 - n * n := by noncomm_ring
      _ = 1 := by rw [hnn, sub_zero]
  have hk'U : x⁻¹ * k ∈ 𝓛.unitFiltration 1 := mul_mem (inv_mem hxU) hk
  refine ⟨x, x⁻¹ * k, hxlev, hk'U, ?_, by rw [mul_inv_cancel_left]⟩
  obtain ⟨p', hp'⟩ : ∃ p' : Module.End K V,
      p' = ((x⁻¹ * k : (Module.End K V)ˣ) : Module.End K V) - 1 := ⟨_, rfl⟩
  have hp'1 : p' ∈ 𝓛.endFiltration 1 := by rw [hp']; exact_mod_cast hk'U.2.2
  have hkp : (k : Module.End K V) = 1 + p := by rw [hp]; abel
  have hp'eq : p' = p - n - n * p := by
    rw [hp', Units.val_mul, hxinv, hkp]; noncomm_ring
  apply 𝓛.mem_unitFiltration_of_sub_mem le_rfl
  have hconj : ((s⁻¹ * (x⁻¹ * k) * s : (Module.End K V)ˣ) : Module.End K V) - 1 =
      (↑s⁻¹ : Module.End K V) * p' * (s : Module.End K V) := by
    rw [hp']
    simp only [Units.val_mul]
    rw [mul_sub, sub_mul, mul_one, Units.inv_mul]
  have hdecomp : p' = ∑ tb ∈ Finset.range e, ∑ ta ∈ Finset.range e, g.ε tb * p' * g.ε ta := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, g.sum_eq, one_mul, mul_one]
  have hsum : (↑s⁻¹ : Module.End K V) * p' * (s : Module.End K V) =
      ∑ tb ∈ Finset.range e, ∑ ta ∈ Finset.range e,
        (↑s⁻¹ : Module.End K V) * (g.ε tb * p' * g.ε ta) * s := by
    conv_lhs => rw [hdecomp]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [hconj, hsum, Nat.cast_one]
  refine Submodule.sum_mem _ fun tb _ => Submodule.sum_mem _ fun ta _ => ?_
  have ha0 : 0 ≤ ((ta : ℤ) - i) % (e : ℤ) := Int.emod_nonneg _ (by omega)
  have ha1 : ((ta : ℤ) - i) % (e : ℤ) < e := Int.emod_lt_of_pos _ (by omega)
  have hadec := Int.emod_add_mul_ediv ((ta : ℤ) - i) e
  have hεa : g.ε (i + ((ta : ℤ) - i) % e) = g.ε ta :=
    g.eps_congr ⟨-(((ta : ℤ) - i) / e), by linarith⟩
  have hlev := g.isLev_of_mem_endFiltration he0 hp'1 (i + ((ta : ℤ) - i) % e) tb
  rw [hεa] at hlev
  have hb0 : 0 ≤ ((tb : ℤ) - (i + ((ta : ℤ) - i) % e + 1)) % (e : ℤ) :=
    Int.emod_nonneg _ (by omega)
  by_cases hsp : (e : ℤ) ∣ (i + ((ta : ℤ) - i) % e) - i ∧
      i + ((ta : ℤ) - i) % e + 1 + ((tb : ℤ) - (i + ((ta : ℤ) - i) % e + 1)) % e =
        i + ((ta : ℤ) - i) % e + 1
  · obtain ⟨hai, hba⟩ := hsp
    have hrem : ((ta : ℤ) - i) % (e : ℤ) = 0 := by
      by_contra hne
      rw [add_sub_cancel_left] at hai
      have := Int.le_of_dvd (by omega) hai
      omega
    have hεta : g.ε ta = g.ε i := by rw [← hεa, hrem, add_zero]
    have hεtb : g.ε tb = g.ε (i + 1) := by
      apply g.eps_congr
      have hrem' : ((tb : ℤ) - (i + ((ta : ℤ) - i) % e + 1)) % (e : ℤ) = 0 := by omega
      rw [hrem, add_zero] at hrem'
      exact Int.dvd_of_emod_eq_zero hrem'
    have e1 : g.ε (i + 1) * n = n := hnlev.left
    have e2 : n * g.ε i = n := hnlev.right
    have hy : g.ε tb * p' * g.ε ta = -(n * (g.ε i * p * g.ε i)) := by
      rw [hεta, hεtb, hp'eq]
      calc g.ε (i + 1) * (p - n - n * p) * g.ε i
          = g.ε (i + 1) * p * g.ε i - (g.ε (i + 1) * n) * g.ε i
            - (g.ε (i + 1) * n) * p * g.ε i := by noncomm_ring
        _ = n - n * g.ε i - n * p * g.ε i := by rw [e1, ← hn]
        _ = -(n * g.ε i * p * g.ε i) := by rw [e2]; noncomm_ring
        _ = -(n * (g.ε i * p * g.ε i)) := by noncomm_ring
    have hm : (i - (i + 1)) % (e : ℤ) = e - 1 := by
      rw [show i - (i + 1) = ((e : ℤ) - 1) + e * (-1) by ring, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have qlev := g.isLev_of_mem_endFiltration he0 hp1 i i
    rw [hm, show i + 1 + ((e : ℤ) - 1) = i + e by ring] at qlev
    have nshift := hnlev.shift 1
    rw [mul_one] at nshift
    have ylev := (qlev.mul nshift).neg
    rw [hy]
    exact conj_swap_mem he hs hs' ylev (by omega) (by rintro ⟨-, h⟩; omega)
  · exact conj_swap_mem he hs hs' hlev (by omega) hsp

/-- For `0 < e`, the block-diagonal part `∑_{r<e} ε_r y ε_r` of an endomorphism `y` commutes
with every idempotent `ε_t`. -/
theorem diag_comm (he : 0 < e) (y : Module.End K V) (t : ℤ) :
    (∑ r ∈ Finset.range e, g.ε r * y * g.ε r) * g.ε t =
      g.ε t * ∑ r ∈ Finset.range e, g.ε r * y * g.ε r := by
  have h0 : 0 ≤ t % (e : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : t % (e : ℤ) < e := Int.emod_lt_of_pos _ (by omega)
  have hlt : (t % (e : ℤ)).toNat < e := by omega
  have hε : g.ε t = g.ε ((t % (e : ℤ)).toNat : ℤ) := g.eps_congr (by
    rw [Int.toNat_of_nonneg h0]
    exact ⟨t / e, by have := Int.emod_add_mul_ediv t e; linarith⟩)
  rw [hε, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_eq_single (t % (e : ℤ)).toNat, Finset.sum_eq_single (t % (e : ℤ)).toNat]
  · rw [mul_assoc, g.idem, ← mul_assoc, ← mul_assoc, g.idem]
  · intro r hr hne
    rw [← mul_assoc, ← mul_assoc,
      g.orth _ _ (not_dvd_sub_of_lt hlt (Finset.mem_range.1 hr) (Ne.symm hne)), zero_mul, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hlt) h
  · intro r hr hne
    rw [mul_assoc, g.orth _ _ (not_dvd_sub_of_lt (Finset.mem_range.1 hr) hlt hne), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hlt) h

/-- **Diagonal part.** Let `0 < e`. Every `u ∈ U(𝔄)` is congruent modulo `U¹(𝔄)` to a unit
`μ ∈ U(𝔄)` whose underlying endomorphism is the block-diagonal part `∑_{t<e} ε_t u ε_t`:
`μ⁻¹ u ∈ U¹(𝔄)`. -/
theorem exists_diagonal (he : 0 < e) {u : (Module.End K V)ˣ} (hu : u ∈ 𝓛.unitFiltration 0) :
    ∃ μ : (Module.End K V)ˣ, μ ∈ 𝓛.unitFiltration 0 ∧
      (μ : Module.End K V) = ∑ t ∈ Finset.range e, g.ε t * u * g.ε t ∧
      μ⁻¹ * u ∈ 𝓛.unitFiltration 1 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : Module.End K V, δ = ∑ t ∈ Finset.range e, g.ε t * u * g.ε t :=
    ⟨_, rfl⟩
  have hq : (u : Module.End K V) - δ ∈ 𝓛.endFiltration 1 := by
    have h1 : (u : Module.End K V) - δ = ∑ tb ∈ Finset.range e,
        ∑ ta ∈ (Finset.range e).erase tb, g.ε tb * u * g.ε ta := by
      calc (u : Module.End K V) - δ
          = (∑ tb ∈ Finset.range e, g.ε tb * u) - ∑ tb ∈ Finset.range e, g.ε tb * u * g.ε tb := by
            rw [hδ, ← Finset.sum_mul, g.sum_eq, one_mul]
        _ = ∑ tb ∈ Finset.range e, (g.ε tb * u - g.ε tb * u * g.ε tb) := by
            rw [Finset.sum_sub_distrib]
        _ = _ := Finset.sum_congr rfl fun tb htb => by
            have := Finset.add_sum_erase (Finset.range e)
              (fun ta : ℕ => g.ε tb * (u : Module.End K V) * g.ε (ta : ℤ)) htb
            have hfull : ∑ x ∈ Finset.range e, g.ε tb * (u : Module.End K V) * g.ε (x : ℤ) =
                g.ε tb * u := by rw [← Finset.mul_sum, g.sum_eq, mul_one]
            rw [hfull] at this
            exact sub_eq_of_eq_add' this.symm
    rw [h1]
    refine Submodule.sum_mem _ fun tb htb => Submodule.sum_mem _ fun ta hta => ?_
    have hta' := Finset.mem_erase.1 hta
    have hlev := g.isLev_of_mem_endFiltration he (d := 0) hu.1 (ta : ℤ) (tb : ℤ)
    have hr0 : 0 ≤ ((tb : ℤ) - ((ta : ℤ) + 0)) % (e : ℤ) := Int.emod_nonneg _ (by omega)
    have hrne : ((tb : ℤ) - ((ta : ℤ) + 0)) % (e : ℤ) ≠ 0 := by
      intro h
      have hd := Int.dvd_of_emod_eq_zero h
      rw [add_zero] at hd
      exact not_dvd_sub_of_lt (Finset.mem_range.1 htb) (Finset.mem_range.1 hta'.2)
        (Ne.symm hta'.1) hd
    exact hlev.mem_one he (by omega)
  have huq : (↑u⁻¹ : Module.End K V) * ((u : Module.End K V) - δ) ∈ 𝓛.endFiltration 1 := by
    simpa using 𝓛.mul_mem_endFiltration (m := 0) hu.2.1 hq
  obtain ⟨g₁, hg₁, hval⟩ := 𝓛.exists_mem_unitFiltration (n := 1) le_rfl
    (neg_mem (by exact_mod_cast huq))
  refine ⟨u * g₁, mul_mem hu (𝓛.unitFiltration_antitone (Nat.zero_le 1) hg₁), ?_, ?_⟩
  · rw [Units.val_mul, hval, ← hδ, mul_add, mul_one, mul_neg, ← mul_assoc, Units.mul_inv,
      one_mul]
    abel
  · have : (u * g₁)⁻¹ * u = g₁⁻¹ := by group
    rw [this]
    exact inv_mem hg₁

/-- **The step along an ascent.** Let `2 ≤ e` and `H = (D ∩ U(𝔄)) U¹(𝔄)`, where the subgroup
`D` contains, for each of its elements `c`, every unit whose underlying endomorphism is the
block-diagonal part `∑_{t<e} ε_t c ε_t`. Let `u` be an affine permutation of period `e` with
`u i < u (i + 1)`, let `v` be monomial for `u` with `v⁻¹` monomial for `u⁻¹`, and let `s ∈ D`
be monomial for the adjacent exchange at `i` with `s⁻¹` monomial for its inverse. Then
`H v H s H ⊆ H v s H`. -/
theorem mul_swap_subset (he : 2 ≤ e) (D : Subgroup (Module.End K V)ˣ)
    (hD : ∀ u μ : (Module.End K V)ˣ, u ∈ D →
      (μ : Module.End K V) = ∑ t ∈ Finset.range e, g.ε t * u * g.ε t → μ ∈ D)
    {i : ℤ} {s v : (Module.End K V)ˣ} {u : Equiv.Perm ℤ} (hu : u ∈ affinePerm e)
    (hs : g.IsMonomial (adjSwap e i) s) (hs' : g.IsMonomial (adjSwap e i)⁻¹ s⁻¹) (hsD : s ∈ D)
    (hv : g.IsMonomial u v) (hv' : g.IsMonomial u⁻¹ v⁻¹) (hasc : u i < u (i + 1)) :
    ((𝓛.unitProduct D : Set (Module.End K V)ˣ) * ({v} : Set (Module.End K V)ˣ) *
        (𝓛.unitProduct D : Set (Module.End K V)ˣ) * ({s} : Set (Module.End K V)ˣ) *
        (𝓛.unitProduct D : Set (Module.End K V)ˣ) : Set (Module.End K V)ˣ) ⊆
      (𝓛.unitProduct D : Set (Module.End K V)ˣ) * ({v * s} : Set (Module.End K V)ˣ) *
        (𝓛.unitProduct D : Set (Module.End K V)ˣ) := by
  have he0 : 0 < e := by omega
  rintro _ ⟨_, ⟨_, ⟨_, ⟨h₁, hh₁, v₀, hv₀, rfl⟩, h₂, hh₂, rfl⟩, s₀, hs₀, rfl⟩, h₃, hh₃, rfl⟩
  rw [Set.mem_singleton_iff] at hv₀ hs₀
  subst v₀
  subst s₀
  obtain ⟨u₂, hu₂D, hu₂0, hk₂⟩ := hh₂
  obtain ⟨μ, hμ0, hμval, hμk⟩ := g.exists_diagonal he0 hu₂0
  have hμD := hD u₂ μ hu₂D hμval
  have hk : μ⁻¹ * h₂ ∈ 𝓛.unitFiltration 1 := by
    have : μ⁻¹ * h₂ = (μ⁻¹ * u₂) * (u₂⁻¹ * h₂) := by group
    rw [this]
    exact mul_mem hμk hk₂
  obtain ⟨x, k', hxlev, hk'U, hsk', hkx⟩ := g.exists_swap_decomposition he hs hs' hk
  have hμc : ∀ t : ℤ, (μ : Module.End K V) * g.ε t = g.ε t * μ := fun t => by
    rw [hμval]; exact g.diag_comm he0 _ t
  have hμc' : ∀ t : ℤ, (↑μ⁻¹ : Module.End K V) * g.ε t = g.ε t * ↑μ⁻¹ := fun t => by
    calc (↑μ⁻¹ : Module.End K V) * g.ε t
        = ↑μ⁻¹ * (g.ε t * μ) * ↑μ⁻¹ := by rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      _ = ↑μ⁻¹ * (μ * g.ε t) * ↑μ⁻¹ := by rw [hμc t]
      _ = g.ε t * ↑μ⁻¹ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hμm : g.IsMonomial 1 μ :=
    ⟨fun t => by simpa using hμc t,
      fun t w hw => by simpa using 𝓛.mem_order.1 hμ0.1 t _ (g.mem_lattice t t w hw)⟩
  have hμm' : g.IsMonomial (1 : Equiv.Perm ℤ)⁻¹ μ⁻¹ :=
    ⟨fun t => by simpa using hμc' t,
      fun t w hw => by simpa using 𝓛.mem_order.1 hμ0.2.1 t _ (g.mem_lattice t t w hw)⟩
  have hx'lev : g.IsLev i (i + 1)
      (((μ * x * μ⁻¹ : (Module.End K V)ˣ) : Module.End K V) - 1) := by
    have h := hxlev.conj (one_mem (affinePerm e)) hμm hμm'
    have e1 : ((μ * x * μ⁻¹ : (Module.End K V)ˣ) : Module.End K V) - 1 =
        (μ : Module.End K V) * ((x : Module.End K V) - 1) * (↑μ⁻¹ : Module.End K V) := by
      simp only [Units.val_mul]
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e1]
    simpa using h
  have hN1 := conj_mem_unitFiltration_one he0 hx'lev hu hv hv' hasc
  have hsμ0 : s⁻¹ * μ * s ∈ 𝓛.unitFiltration 0 := by
    rw [𝓛.mem_unitFiltration_zero]
    refine ⟨?_, ?_⟩
    · simp only [Units.val_mul]
      exact conj_swap_mem_order he hs hs' hμ0.1 hμc
    · rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
      simp only [Units.val_mul]
      exact conj_swap_mem_order he hs hs' hμ0.2.1 hμc'
  have hsμD : s⁻¹ * μ * s ∈ D := mul_mem (mul_mem (inv_mem hsD) hμD) hsD
  have hN := 𝓛.unitFiltration_one_le_unitProduct D
  refine ⟨h₁ * (v * (μ * x * μ⁻¹) * v⁻¹) * (v * s),
    ⟨_, mul_mem hh₁ (hN hN1), _, rfl, rfl⟩,
    (s⁻¹ * μ * s) * (s⁻¹ * k' * s) * h₃,
    mul_mem (mul_mem (𝓛.mem_unitProduct_of_mem hsμD hsμ0) (hN hsk')) hh₃, ?_⟩
  have h₂eq : h₂ = μ * (x * k') := by rw [← hkx]; group
  rw [h₂eq]
  group

/-- If the levels are nondegenerate (`ε_t L_t ⊄ L_{t+1}` for all `t`), `w⁻¹` is monomial for
`u⁻¹` and `w` maps `L_t` into itself, then `u` maps the ray `[t, ∞)` into itself. -/
theorem IsMonomial.le_apply (hnd : ∀ t : ℤ, ∃ v ∈ 𝓛.lattice t, g.ε t v ∉ 𝓛.lattice (t + 1))
    {u : Equiv.Perm ℤ} {w : (Module.End K V)ˣ} (hw' : g.IsMonomial u⁻¹ w⁻¹) {t : ℤ}
    (hmap : ∀ v ∈ 𝓛.lattice t, (w : Module.End K V) v ∈ 𝓛.lattice t) {s : ℤ} (hts : t ≤ s) :
    t ≤ u s := by
  by_contra hlt
  obtain ⟨v, hv, hvn⟩ := hnd (u s)
  have h1 := hw'.maps (u s) v hv
  rw [show u⁻¹ (u s) = s from u.symm_apply_apply s] at h1
  have h2 := hmap _ (𝓛.antitone hts h1)
  have h3 : (w : Module.End K V) ((↑w⁻¹ : Module.End K V) (g.ε (u s) v)) = g.ε (u s) v := by
    rw [← Module.End.mul_apply, Units.mul_inv]
    rfl
  rw [h3] at h2
  exact hvn (𝓛.antitone (by omega) h2)

/-- If the levels are nondegenerate, `w` is monomial for `u`, `w⁻¹` is monomial for `u⁻¹`, and
`w` and `w⁻¹` both map `L_t` into itself, then `t ≤ u s ↔ t ≤ s` for every `s`. -/
theorem IsMonomial.le_apply_iff
    (hnd : ∀ t : ℤ, ∃ v ∈ 𝓛.lattice t, g.ε t v ∉ 𝓛.lattice (t + 1))
    {u : Equiv.Perm ℤ} {w : (Module.End K V)ˣ} (hw : g.IsMonomial u w)
    (hw' : g.IsMonomial u⁻¹ w⁻¹) {t : ℤ}
    (hmap : ∀ v ∈ 𝓛.lattice t, (w : Module.End K V) v ∈ 𝓛.lattice t)
    (hmap' : ∀ v ∈ 𝓛.lattice t, (↑w⁻¹ : Module.End K V) v ∈ 𝓛.lattice t) (s : ℤ) :
    t ≤ u s ↔ t ≤ s := by
  constructor
  · intro h
    have hw2 : g.IsMonomial (u⁻¹)⁻¹ (w⁻¹)⁻¹ := by rw [inv_inv, inv_inv]; exact hw
    have := IsMonomial.le_apply hnd hw2 hmap' h
    rwa [show u⁻¹ (u s) = s from u.symm_apply_apply s] at this
  · exact IsMonomial.le_apply hnd hw' hmap

end BlockGrading

end Langlands.BushnellKutzko
