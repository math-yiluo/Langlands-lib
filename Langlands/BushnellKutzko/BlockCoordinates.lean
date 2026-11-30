import Langlands.BushnellKutzko.BlockLevelCalculus

/-! # Block coordinates of a lattice chain: the block grading and the monomial elements -/

noncomputable section

namespace Langlands.BushnellKutzko

open scoped Pointwise

universe uO uF uE uV

namespace AffinePerm

variable {e : ℕ}

theorem natCast_pos_of_neZero (e : ℕ) [NeZero e] : (0 : ℤ) < (e : ℤ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e)

/-- The residue of an integer modulo `e`, as an element of `Fin e`. -/
def res (e : ℕ) [NeZero e] (x : ℤ) : Fin e :=
  ⟨(x % (e : ℤ)).toNat, by
    have h0 := natCast_pos_of_neZero e
    have h1 := Int.emod_nonneg x h0.ne'
    have h2 := Int.emod_lt_of_pos x h0
    omega⟩

theorem res_add_mul_ediv [NeZero e] (x : ℤ) : ((res e x : ℕ) : ℤ) + e * (x / e) = x := by
  have h0 := natCast_pos_of_neZero e
  have h1 := Int.emod_nonneg x h0.ne'
  have h := Int.emod_add_mul_ediv x e
  change (((x % (e : ℤ)).toNat : ℕ) : ℤ) + e * (x / e) = x
  rw [Int.toNat_of_nonneg h1]
  exact h

/-- Uniqueness of the division with remainder in `Fin e`. -/
theorem res_eq_and_ediv_eq [NeZero e] {x q : ℤ} {r : Fin e}
    (h : x = ((r : ℕ) : ℤ) + e * q) : res e x = r ∧ x / e = q := by
  have h0 := natCast_pos_of_neZero e
  have hr : ((r : ℕ) : ℤ) < e := by exact_mod_cast r.2
  have hmod : x % (e : ℤ) = ((r : ℕ) : ℤ) := by
    rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hr]
  refine ⟨Fin.ext ?_, ?_⟩
  · change (x % (e : ℤ)).toNat = (r : ℕ)
    rw [hmod]
    exact Int.toNat_natCast _
  · have h1 := Int.emod_add_mul_ediv x e
    rw [hmod] at h1
    have h2 : (e : ℤ) * (x / e) = e * q := by linarith
    exact mul_left_cancel₀ h0.ne' h2

/-- An affine permutation of period `e` preserves congruence modulo `e`, in both directions. -/
theorem dvd_apply_sub_iff {u : Equiv.Perm ℤ} (hu : u ∈ affinePerm e) (a b : ℤ) :
    (e : ℤ) ∣ u a - u b ↔ (e : ℤ) ∣ a - b := by
  have key : ∀ {w : Equiv.Perm ℤ}, w ∈ affinePerm e → ∀ a b : ℤ, (e : ℤ) ∣ a - b →
      (e : ℤ) ∣ w a - w b := by
    rintro w hw a b ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [show a = b + e * q by linarith, apply_add_mul hw]
    ring
  refine ⟨fun h => ?_, key hu a b⟩
  have h1 := key (inv_mem hu) (u a) (u b) h
  rwa [show u⁻¹ (u a) = a from u.symm_apply_apply a,
    show u⁻¹ (u b) = b from u.symm_apply_apply b] at h1

/-- The permutation of `ℤ` that sends `i + e c`, `0 ≤ i < e`, to `τ i + e (a i + c)`. -/
def ofPermEquiv [NeZero e] (τ : Equiv.Perm (Fin e)) (a : Fin e → ℤ) : Equiv.Perm ℤ where
  toFun t := ((τ (res e t) : ℕ) : ℤ) + e * (a (res e t) + t / e)
  invFun s := ((τ.symm (res e s) : ℕ) : ℤ) + e * (s / e - a (τ.symm (res e s)))
  left_inv t := by
    obtain ⟨h1, h2⟩ := res_eq_and_ediv_eq (e := e)
      (x := ((τ (res e t) : ℕ) : ℤ) + e * (a (res e t) + t / e)) rfl
    dsimp only
    rw [h1, h2, Equiv.symm_apply_apply,
      show a (res e t) + t / (e : ℤ) - a (res e t) = t / e by ring]
    exact res_add_mul_ediv t
  right_inv s := by
    obtain ⟨h1, h2⟩ := res_eq_and_ediv_eq (e := e)
      (x := ((τ.symm (res e s) : ℕ) : ℤ) + e * (s / e - a (τ.symm (res e s)))) rfl
    dsimp only
    rw [h1, h2, Equiv.apply_symm_apply,
      show a (τ.symm (res e s)) + (s / (e : ℤ) - a (τ.symm (res e s))) = s / e by ring]
    exact res_add_mul_ediv s

theorem ofPermEquiv_mem [NeZero e] (τ : Equiv.Perm (Fin e)) (a : Fin e → ℤ) :
    ofPermEquiv τ a ∈ affinePerm e := by
  intro t
  have h := res_add_mul_ediv (e := e) t
  obtain ⟨h1, h2⟩ := res_eq_and_ediv_eq (e := e) (x := t + e) (r := res e t) (q := t / e + 1)
    (by linarith)
  change ((τ (res e (t + e)) : ℕ) : ℤ) + e * (a (res e (t + e)) + (t + e) / e) =
    ((τ (res e t) : ℕ) : ℤ) + e * (a (res e t) + t / e) + e
  rw [h1, h2]
  ring

/-- The affine permutation of period `e` with residue permutation `τ` and translation parts
`a`. -/
def ofPerm [NeZero e] (τ : Equiv.Perm (Fin e)) (a : Fin e → ℤ) : affinePerm e :=
  ⟨ofPermEquiv τ a, ofPermEquiv_mem τ a⟩

theorem ofPerm_apply_fin [NeZero e] (τ : Equiv.Perm (Fin e)) (a : Fin e → ℤ) (i : Fin e) :
    (ofPerm τ a : Equiv.Perm ℤ) ((i : ℕ) : ℤ) = ((τ i : ℕ) : ℤ) + e * a i := by
  obtain ⟨h1, h2⟩ := res_eq_and_ediv_eq (e := e) (x := ((i : ℕ) : ℤ)) (r := i) (q := 0)
    (by ring)
  change ((τ (res e ((i : ℕ) : ℤ)) : ℕ) : ℤ) + e * (a (res e ((i : ℕ) : ℤ)) + ((i : ℕ) : ℤ) / e) =
    ((τ i : ℕ) : ℤ) + e * a i
  rw [h1, h2, add_zero]

/-- The permutation of the residues modulo `e` induced by an affine permutation of period
`e`. -/
def resPerm [NeZero e] (u : affinePerm e) : Equiv.Perm (Fin e) where
  toFun j := res e ((u : Equiv.Perm ℤ) ((j : ℕ) : ℤ))
  invFun j := res e ((u : Equiv.Perm ℤ).symm ((j : ℕ) : ℤ))
  left_inv j := by
    have h := res_add_mul_ediv (e := e) ((u : Equiv.Perm ℤ) ((j : ℕ) : ℤ))
    have hinv : (u : Equiv.Perm ℤ)⁻¹ ∈ affinePerm e := inv_mem u.2
    have h2 : (u : Equiv.Perm ℤ).symm
        ((res e ((u : Equiv.Perm ℤ) ((j : ℕ) : ℤ)) : ℕ) : ℤ) =
        ((j : ℕ) : ℤ) + e * (-((u : Equiv.Perm ℤ) ((j : ℕ) : ℤ) / e)) := by
      have h3 := apply_add_mul hinv ((u : Equiv.Perm ℤ) ((j : ℕ) : ℤ))
        (-((u : Equiv.Perm ℤ) ((j : ℕ) : ℤ) / e))
      rw [show (u : Equiv.Perm ℤ) ((j : ℕ) : ℤ) + e * (-((u : Equiv.Perm ℤ) ((j : ℕ) : ℤ) / e)) =
        ((res e ((u : Equiv.Perm ℤ) ((j : ℕ) : ℤ)) : ℕ) : ℤ) by linarith] at h3
      rw [show ((u : Equiv.Perm ℤ)⁻¹ : Equiv.Perm ℤ) = (u : Equiv.Perm ℤ).symm from rfl,
        Equiv.symm_apply_apply] at h3
      exact h3
    exact (res_eq_and_ediv_eq h2).1
  right_inv j := by
    have h := res_add_mul_ediv (e := e) ((u : Equiv.Perm ℤ).symm ((j : ℕ) : ℤ))
    have h2 : (u : Equiv.Perm ℤ)
        ((res e ((u : Equiv.Perm ℤ).symm ((j : ℕ) : ℤ)) : ℕ) : ℤ) =
        ((j : ℕ) : ℤ) + e * (-((u : Equiv.Perm ℤ).symm ((j : ℕ) : ℤ) / e)) := by
      have h3 := apply_add_mul u.2 ((u : Equiv.Perm ℤ).symm ((j : ℕ) : ℤ))
        (-((u : Equiv.Perm ℤ).symm ((j : ℕ) : ℤ) / e))
      rw [show (u : Equiv.Perm ℤ).symm ((j : ℕ) : ℤ) +
          e * (-((u : Equiv.Perm ℤ).symm ((j : ℕ) : ℤ) / e)) =
        ((res e ((u : Equiv.Perm ℤ).symm ((j : ℕ) : ℤ)) : ℕ) : ℤ) by linarith,
        Equiv.apply_symm_apply] at h3
      exact h3
    exact (res_eq_and_ediv_eq h2).1

theorem resPerm_apply [NeZero e] (u : affinePerm e) (j : Fin e) :
    resPerm u j = res e ((u : Equiv.Perm ℤ) ((j : ℕ) : ℤ)) := rfl

end AffinePerm

open AffinePerm

variable {O : Type uO} {F : Type uF} {E : Type uE} {V : Type uV} [CommRing O] [Field F]
  [Algebra O F] [Field E] [Algebra F E] [AddCommGroup V] [Module F V] [Module O V]
  [IsScalarTower O F V] [Module E V] [IsScalarTower F E V]

variable (F E V) in
/-- Restriction of scalars from `E` to `F` on the automorphism groups. -/
def restrictScalarsUnits : (Module.End E V)ˣ →* (Module.End F V)ˣ :=
  Units.map {
    toFun := LinearMap.restrictScalars F
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

namespace BlockGrading

variable {𝓛 : LatticeChain O F V} {e : ℕ} {g : BlockGrading 𝓛 e}

/-- For `0 < e`, a monomial element for `u` maps `L_t` into `L_{t'}` as soon as `u` maps the ray
`[t, ∞)` into the ray `[t', ∞)`. -/
theorem IsMonomial.apply_mem (he : 0 < e) {u : Equiv.Perm ℤ} {w : (Module.End F V)ˣ}
    (hw : g.IsMonomial u w) {t t' : ℤ} (h : ∀ s : ℤ, t ≤ s → t' ≤ u s) {v : V}
    (hv : v ∈ 𝓛.lattice t) : (w : Module.End F V) v ∈ 𝓛.lattice t' := by
  have hsum : v = ∑ r ∈ Finset.range e, g.ε (r : ℤ) v := by
    conv_lhs => rw [← Module.End.one_apply (R := F) v, ← g.sum_eq, LinearMap.sum_apply]
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have h1 := g.eps_mem_emod he r t v hv
  have h0 : 0 ≤ ((r : ℤ) - t) % (e : ℤ) := Int.emod_nonneg _ (by omega)
  have hdec := Int.emod_add_mul_ediv ((r : ℤ) - t) e
  have hs : g.ε (t + ((r : ℤ) - t) % (e : ℤ)) = g.ε (r : ℤ) :=
    g.eps_congr ⟨-(((r : ℤ) - t) / e), by linarith⟩
  have h2 := hw.maps (t + ((r : ℤ) - t) % (e : ℤ)) (g.ε (r : ℤ) v) h1
  rw [hs, g.eps_apply_eps] at h2
  exact 𝓛.antitone (h _ (by omega)) h2

/-- Let `0 < e`, let `w` be monomial for `u` and `w⁻¹` monomial for `u⁻¹`. Then `w` maps `L_t`
onto `L_{t'}` when `u` maps the ray `[t, ∞)` onto the ray `[t', ∞)`. -/
theorem IsMonomial.map_lattice_eq (he : 0 < e) {u : Equiv.Perm ℤ} {w : (Module.End F V)ˣ}
    (hw : g.IsMonomial u w) (hw' : g.IsMonomial u⁻¹ w⁻¹) {t t' : ℤ}
    (h : ∀ s : ℤ, t ≤ s ↔ t' ≤ u s) :
    (𝓛.lattice t).map ((w : Module.End F V).restrictScalars O) = 𝓛.lattice t' := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact hw.apply_mem he (fun s hs => (h s).1 hs) hv
  · intro x hx
    have h1 : (↑w⁻¹ : Module.End F V) x ∈ 𝓛.lattice t :=
      hw'.apply_mem he (fun s hs => by
        rw [h (u⁻¹ s), show u (u⁻¹ s) = s from u.apply_symm_apply s]
        exact hs) hx
    refine ⟨_, h1, ?_⟩
    change (w : Module.End F V) ((↑w⁻¹ : Module.End F V) x) = x
    rw [← Module.End.mul_apply, Units.mul_inv]
    rfl

end BlockGrading

/-- **Block coordinates of a lattice chain.** A basis `B` of `V` over an extension field `E`,
indexed by `e` blocks of `f` vectors, a nonzero `ϖ ∈ E` and sets `C m ⊆ E`, `m ∈ ℤ`, such that
the lattice `L_t` consists of the vectors whose coordinate at a vector of the block `i` lies in
`C (t - i)`; the sets `C m` contain `0`, satisfy `ϖ ^ q C m = C (m + e q)`, only change at the
multiples of `e` (`C m ⊆ C (m + 1)` for `e ∤ m`), and `1 ∈ C 0 ∖ C 1`. -/
structure BlockCoordinates (𝓛 : LatticeChain O F V) (E : Type uE) [Field E] [Module E V]
    (e f : ℕ) where
  /-- The basis, indexed by blocks. -/
  basis : Module.Basis (Fin e × Fin f) E V
  /-- The scalar whose multiplication shifts the chain by one period. -/
  ϖ : E
  ϖ_ne_zero : ϖ ≠ 0
  /-- The coordinates allowed at relative level `m`. -/
  C : ℤ → Set E
  mem_lattice_iff : ∀ (t : ℤ) (x : V), x ∈ 𝓛.lattice t ↔
    ∀ (i : Fin e) (k : Fin f), basis.repr x (i, k) ∈ C (t - ((i : ℕ) : ℤ))
  zero_mem : ∀ m : ℤ, (0 : E) ∈ C m
  zpow_mul_mem_iff : ∀ (m q : ℤ) (c : E), ϖ ^ q * c ∈ C (m + e * q) ↔ c ∈ C m
  subset_succ : ∀ m : ℤ, ¬ (e : ℤ) ∣ m → C m ⊆ C (m + 1)
  one_mem : (1 : E) ∈ C 0
  one_notMem : (1 : E) ∉ C 1

namespace BlockCoordinates

variable {𝓛 : LatticeChain O F V} {e f : ℕ} (X : BlockCoordinates 𝓛 E e f)

omit [Algebra F E] [IsScalarTower F E V] in
theorem smul_basis_mem_iff (c : E) (p : Fin e × Fin f) (t : ℤ) :
    c • X.basis p ∈ 𝓛.lattice t ↔ c ∈ X.C (t - ((p.1 : ℕ) : ℤ)) := by
  classical
  rw [X.mem_lattice_iff]
  have hrepr : X.basis.repr (c • X.basis p) = Finsupp.single p c := by
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hrepr]
  constructor
  · intro h
    have h1 := h p.1 p.2
    rwa [Finsupp.single_eq_same] at h1
  · intro h i k
    by_cases hp : p = (i, k)
    · subst hp
      rwa [Finsupp.single_eq_same]
    · rw [Finsupp.single_apply, ite_eq_right hp]
      exact X.zero_mem _

omit [Algebra F E] [IsScalarTower F E V] in
include X in
/-- The blocks are nonempty: otherwise all the lattices of the chain would coincide. -/
theorem pos_f : 0 < f := by
  rcases Nat.eq_zero_or_pos f with hf | hf
  · subst hf
    exfalso
    have h : ∀ (t : ℤ) (x : V), x ∈ 𝓛.lattice t :=
      fun t x => (X.mem_lattice_iff t x).2 fun _ k => k.elim0
    exact lt_irrefl _ (lt_of_lt_of_le (𝓛.lattice_succ_lt 0) fun x _ => h _ x)
  · exact hf

omit [Algebra F E] [IsScalarTower F E V] in
/-- An `E`-linear map sends `L_t` into `L_s` as soon as it does so on the multiples of the
basis vectors lying in `L_t`. -/
theorem apply_mem_of_forall (T : Module.End E V) {t s : ℤ}
    (h : ∀ (p : Fin e × Fin f) (c : E), c ∈ X.C (t - ((p.1 : ℕ) : ℤ)) →
      T (c • X.basis p) ∈ 𝓛.lattice s) {x : V} (hx : x ∈ 𝓛.lattice t) :
    T x ∈ 𝓛.lattice s := by
  have hsum : T x = ∑ p, T (X.basis.repr x p • X.basis p) := by
    conv_lhs => rw [← X.basis.sum_repr x, map_sum]
  rw [hsum]
  exact Submodule.sum_mem _ fun p _ => h p _ ((X.mem_lattice_iff t x).1 hx p.1 p.2)

/-- The projection onto the blocks of index congruent to `t` modulo `e`. -/
def eps (t : ℤ) : Module.End E V :=
  X.basis.constr E fun p => if (e : ℤ) ∣ ((p.1 : ℕ) : ℤ) - t then X.basis p else 0

omit [Algebra F E] [IsScalarTower F E V] in
theorem eps_basis (t : ℤ) (p : Fin e × Fin f) :
    X.eps t (X.basis p) = if (e : ℤ) ∣ ((p.1 : ℕ) : ℤ) - t then X.basis p else 0 :=
  X.basis.constr_basis E _ p

omit [Algebra F E] [IsScalarTower F E V] in
theorem eps_smul_basis (t : ℤ) (c : E) (p : Fin e × Fin f) :
    X.eps t (c • X.basis p) =
      if (e : ℤ) ∣ ((p.1 : ℕ) : ℤ) - t then c • X.basis p else 0 := by
  rw [map_smul, eps_basis]
  split_ifs
  · rfl
  · rw [smul_zero]

omit [Algebra F E] [IsScalarTower F E V] in
theorem eps_eq_of_dvd {s t : ℤ} (h : (e : ℤ) ∣ s - t) : X.eps s = X.eps t := by
  apply X.basis.ext
  intro p
  have hiff : (e : ℤ) ∣ ((p.1 : ℕ) : ℤ) - s ↔ (e : ℤ) ∣ ((p.1 : ℕ) : ℤ) - t := by
    constructor
    · intro h1
      have h2 := dvd_add h1 h
      rwa [show ((p.1 : ℕ) : ℤ) - s + (s - t) = ((p.1 : ℕ) : ℤ) - t by ring] at h2
    · intro h1
      have h2 := dvd_sub h1 h
      rwa [show ((p.1 : ℕ) : ℤ) - t - (s - t) = ((p.1 : ℕ) : ℤ) - s by ring] at h2
  rw [eps_basis, eps_basis]
  simp only [hiff]

omit [Algebra F E] [IsScalarTower F E V] in
theorem eps_mul_self (t : ℤ) : X.eps t * X.eps t = X.eps t := by
  apply X.basis.ext
  intro p
  rw [Module.End.mul_apply, eps_basis]
  split_ifs with hd
  · rw [eps_basis, ite_eq_left hd]
  · rw [map_zero]

omit [Algebra F E] [IsScalarTower F E V] in
theorem eps_mul_of_not_dvd {s t : ℤ} (h : ¬ (e : ℤ) ∣ s - t) : X.eps s * X.eps t = 0 := by
  apply X.basis.ext
  intro p
  rw [Module.End.mul_apply, eps_basis, LinearMap.zero_apply]
  split_ifs with ht
  · rw [eps_basis, ite_eq_right]
    intro hs
    apply h
    have h2 := dvd_sub ht hs
    rwa [show ((p.1 : ℕ) : ℤ) - t - (((p.1 : ℕ) : ℤ) - s) = s - t by ring] at h2
  · rw [map_zero]

omit [Algebra F E] [IsScalarTower F E V] in
theorem sum_eps : ∑ t ∈ Finset.range e, X.eps (t : ℤ) = 1 := by
  apply X.basis.ext
  intro p
  rw [LinearMap.sum_apply, Finset.sum_eq_single (p.1 : ℕ)]
  · rw [eps_basis, ite_eq_left (by simp)]
    rfl
  · intro t ht hne
    rw [eps_basis, ite_eq_right]
    exact BlockGrading.not_dvd_sub_of_lt p.1.2 (Finset.mem_range.1 ht) (Ne.symm hne)
  · intro h
    exact absurd (Finset.mem_range.2 p.1.2) h

/-- The block grading of the chain defined by block coordinates. -/
def grading : BlockGrading 𝓛 e where
  ε t := (X.eps t).restrictScalars F
  periodic t := by rw [X.eps_eq_of_dvd (show (e : ℤ) ∣ t + e - t by simp)]
  idem t := congrArg (LinearMap.restrictScalars F) (X.eps_mul_self t)
  orth s t h := congrArg (LinearMap.restrictScalars F) (X.eps_mul_of_not_dvd h)
  sum_eq := by
    ext v
    have h := LinearMap.congr_fun X.sum_eps v
    simpa [LinearMap.sum_apply] using h
  mem_lattice t s v hv := by
    change X.eps t v ∈ 𝓛.lattice s
    refine X.apply_mem_of_forall (X.eps t) (fun p c hc => ?_) hv
    rw [eps_smul_basis]
    split_ifs
    · exact (X.smul_basis_mem_iff c p s).2 hc
    · exact Submodule.zero_mem _
  jump t s v h hv := by
    change X.eps t v ∈ 𝓛.lattice (s + 1)
    refine X.apply_mem_of_forall (X.eps t) (fun p c hc => ?_) hv
    rw [eps_smul_basis]
    split_ifs with hd
    · refine (X.smul_basis_mem_iff c p (s + 1)).2 ?_
      have h1 := X.subset_succ (s - ((p.1 : ℕ) : ℤ)) (fun h' => h (by
        have h2 := dvd_add h' hd
        rwa [show s - ((p.1 : ℕ) : ℤ) + (((p.1 : ℕ) : ℤ) - t) = s - t by ring] at h2)) hc
      rwa [show s - ((p.1 : ℕ) : ℤ) + 1 = s + 1 - ((p.1 : ℕ) : ℤ) by ring] at h1
    · exact Submodule.zero_mem _

theorem grading_ε (t : ℤ) : X.grading.ε t = (X.eps t).restrictScalars F := rfl

/-- The `E`-linear map attached to a permutation `u` of `ℤ`: it sends the vector `B (i, k)` to
`ϖ ^ c • B (j, k)`, where `u i = j + e c` with `0 ≤ j < e`. -/
def monLin [NeZero e] (u : Equiv.Perm ℤ) : Module.End E V :=
  X.basis.constr E fun p =>
    X.ϖ ^ (u ((p.1 : ℕ) : ℤ) / (e : ℤ)) • X.basis (res e (u ((p.1 : ℕ) : ℤ)), p.2)

omit [Algebra F E] [IsScalarTower F E V] in
theorem monLin_basis [NeZero e] (u : Equiv.Perm ℤ) (p : Fin e × Fin f) :
    X.monLin u (X.basis p) =
      X.ϖ ^ (u ((p.1 : ℕ) : ℤ) / (e : ℤ)) • X.basis (res e (u ((p.1 : ℕ) : ℤ)), p.2) :=
  X.basis.constr_basis E _ p

omit [Algebra F E] [IsScalarTower F E V] in
theorem monLin_basis_of_eq [NeZero e] (u : Equiv.Perm ℤ) (i : Fin e) (k : Fin f) {r : Fin e}
    {q : ℤ} (h : u ((i : ℕ) : ℤ) = ((r : ℕ) : ℤ) + e * q) :
    X.monLin u (X.basis (i, k)) = X.ϖ ^ q • X.basis (r, k) := by
  obtain ⟨h1, h2⟩ := res_eq_and_ediv_eq h
  rw [monLin_basis]
  simp only [h1, h2]

omit [Algebra F E] [IsScalarTower F E V] in
theorem monLin_one [NeZero e] : X.monLin 1 = 1 := by
  apply X.basis.ext
  rintro ⟨i, k⟩
  rw [X.monLin_basis_of_eq 1 i k (r := i) (q := 0) (by simp), zpow_zero, one_smul]
  rfl

omit [Algebra F E] [IsScalarTower F E V] in
theorem monLin_mul [NeZero e] {u : Equiv.Perm ℤ} (hu : u ∈ affinePerm e) (u' : Equiv.Perm ℤ) :
    X.monLin (u * u') = X.monLin u * X.monLin u' := by
  apply X.basis.ext
  rintro ⟨i, k⟩
  have h' := res_add_mul_ediv (e := e) (u' ((i : ℕ) : ℤ))
  have h'' := res_add_mul_ediv (e := e) (u ((res e (u' ((i : ℕ) : ℤ)) : ℕ) : ℤ))
  have h3 : (u * u') ((i : ℕ) : ℤ) =
      ((res e (u ((res e (u' ((i : ℕ) : ℤ)) : ℕ) : ℤ)) : ℕ) : ℤ) +
        e * (u ((res e (u' ((i : ℕ) : ℤ)) : ℕ) : ℤ) / e + u' ((i : ℕ) : ℤ) / e) := by
    have h4 : u (u' ((i : ℕ) : ℤ)) =
        u ((res e (u' ((i : ℕ) : ℤ)) : ℕ) : ℤ) + e * (u' ((i : ℕ) : ℤ) / e) := by
      rw [← apply_add_mul hu, h']
    rw [Equiv.Perm.mul_apply, h4]
    linarith
  rw [X.monLin_basis_of_eq _ i k h3, Module.End.mul_apply, X.monLin_basis_of_eq u' i k h'.symm,
    map_smul, X.monLin_basis_of_eq u _ k h''.symm, smul_smul, ← zpow_add₀ X.ϖ_ne_zero, add_comm]

/-- The monomial elements, as a homomorphism from the affine permutations of period `e` to the
endomorphisms. -/
def monHom [NeZero e] : affinePerm e →* Module.End E V where
  toFun u := X.monLin (u : Equiv.Perm ℤ)
  map_one' := X.monLin_one
  map_mul' u u' := X.monLin_mul u.2 u'

/-- **The monomial elements.** The homomorphism from the affine permutations of period `e` to
`Aut_E(V)` sending `u` to the automorphism `B (i, k) ↦ ϖ ^ c • B (j, k)`, `u i = j + e c`. -/
def mon [NeZero e] : affinePerm e →* (Module.End E V)ˣ := X.monHom.toHomUnits

omit [Algebra F E] [IsScalarTower F E V] in
theorem coe_mon [NeZero e] (u : affinePerm e) :
    ((X.mon u : (Module.End E V)ˣ) : Module.End E V) = X.monLin (u : Equiv.Perm ℤ) := rfl

/-- The monomial elements in `Aut_F(V)`. -/
def monF [NeZero e] : affinePerm e →* (Module.End F V)ˣ :=
  (restrictScalarsUnits F E V).comp X.mon

theorem coe_monF [NeZero e] (u : affinePerm e) :
    ((X.monF u : (Module.End F V)ˣ) : Module.End F V) =
      (X.monLin (u : Equiv.Perm ℤ)).restrictScalars F := rfl

theorem monF_apply [NeZero e] (u : affinePerm e) (v : V) :
    ((X.monF u : (Module.End F V)ˣ) : Module.End F V) v = X.monLin (u : Equiv.Perm ℤ) v := rfl

omit [Algebra F E] [IsScalarTower F E V] in
/-- The monomial element of the affine permutation with residue permutation `τ` and
translation parts `a`. -/
theorem monLin_ofPerm [NeZero e] (τ : Equiv.Perm (Fin e)) (a : Fin e → ℤ) (i : Fin e)
    (k : Fin f) :
    X.monLin (ofPerm τ a : Equiv.Perm ℤ) (X.basis (i, k)) = X.ϖ ^ a i • X.basis (τ i, k) :=
  X.monLin_basis_of_eq _ i k (ofPerm_apply_fin τ a i)

omit [Algebra F E] [IsScalarTower F E V] in
theorem eq_monLin_ofPerm [NeZero e] {w : Module.End E V} {τ : Equiv.Perm (Fin e)}
    {a : Fin e → ℤ} (hw : ∀ i k, w (X.basis (i, k)) = X.ϖ ^ a i • X.basis (τ i, k)) :
    w = X.monLin (ofPerm τ a : Equiv.Perm ℤ) := by
  apply X.basis.ext
  rintro ⟨i, k⟩
  rw [hw, X.monLin_ofPerm]

omit [Algebra F E] [IsScalarTower F E V] in
theorem monLin_mul_eps [NeZero e] {u : Equiv.Perm ℤ} (hu : u ∈ affinePerm e) (t : ℤ) :
    X.monLin u * X.eps t = X.eps (u t) * X.monLin u := by
  apply X.basis.ext
  rintro ⟨i, k⟩
  have h' := res_add_mul_ediv (e := e) (u ((i : ℕ) : ℤ))
  have hiff : (e : ℤ) ∣ ((res e (u ((i : ℕ) : ℤ)) : ℕ) : ℤ) - u t ↔
      (e : ℤ) ∣ ((i : ℕ) : ℤ) - t := by
    rw [← dvd_apply_sub_iff hu ((i : ℕ) : ℤ) t]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q + u ((i : ℕ) : ℤ) / e, by linarith⟩
    · rintro ⟨q, hq⟩
      exact ⟨q - u ((i : ℕ) : ℤ) / e, by linarith⟩
  rw [Module.End.mul_apply, Module.End.mul_apply, eps_basis,
    X.monLin_basis_of_eq u i k h'.symm, map_smul, eps_basis]
  by_cases hd : (e : ℤ) ∣ ((i : ℕ) : ℤ) - t
  · rw [ite_eq_left hd, ite_eq_left (hiff.2 hd), X.monLin_basis_of_eq u i k h'.symm]
  · rw [ite_eq_right hd, ite_eq_right (mt hiff.1 hd), map_zero, smul_zero]

/-- The monomial element of `u` is monomial for `u` with respect to the block grading. -/
theorem isMonomial [NeZero e] (u : affinePerm e) :
    X.grading.IsMonomial (u : Equiv.Perm ℤ) (X.monF u) where
  comm t := congrArg (LinearMap.restrictScalars F) (X.monLin_mul_eps u.2 t)
  maps t v hv := by
    change (X.monLin (u : Equiv.Perm ℤ) * X.eps t) v ∈ 𝓛.lattice ((u : Equiv.Perm ℤ) t)
    refine X.apply_mem_of_forall _ (fun p c hc => ?_) hv
    obtain ⟨i, k⟩ := p
    have h' := res_add_mul_ediv (e := e) ((u : Equiv.Perm ℤ) ((i : ℕ) : ℤ))
    rw [Module.End.mul_apply, eps_smul_basis]
    split_ifs with hd
    · rw [map_smul, X.monLin_basis_of_eq _ i k h'.symm, smul_smul, smul_basis_mem_iff, mul_comm]
      obtain ⟨d, hd⟩ := hd
      have ht : (u : Equiv.Perm ℤ) t = (u : Equiv.Perm ℤ) ((i : ℕ) : ℤ) + e * (-d) := by
        rw [← apply_add_mul u.2]
        congr 1
        linarith
      have h1 := (X.zpow_mul_mem_iff (t - ((i : ℕ) : ℤ))
        ((u : Equiv.Perm ℤ) ((i : ℕ) : ℤ) / e) c).2 hc
      have heq : (u : Equiv.Perm ℤ) t -
          ((res e ((u : Equiv.Perm ℤ) ((i : ℕ) : ℤ)) : ℕ) : ℤ) =
          t - ((i : ℕ) : ℤ) + e * ((u : Equiv.Perm ℤ) ((i : ℕ) : ℤ) / e) := by
        linarith
      rw [heq]
      exact h1
    · rw [map_zero]
      exact Submodule.zero_mem _

theorem isMonomial_inv [NeZero e] (u : affinePerm e) :
    X.grading.IsMonomial (u : Equiv.Perm ℤ)⁻¹ (X.monF u)⁻¹ := by
  rw [← map_inv]
  exact X.isMonomial u⁻¹

/-- The levels of the block grading are nondegenerate: `ε_t L_t ⊄ L_{t+1}`. -/
theorem nondegenerate [NeZero e] (hf : 0 < f) (t : ℤ) :
    ∃ v ∈ 𝓛.lattice t, X.grading.ε t v ∉ 𝓛.lattice (t + 1) := by
  have h' := res_add_mul_ediv (e := e) t
  have hd : (e : ℤ) ∣ ((res e t : ℕ) : ℤ) - t := ⟨-(t / e), by linarith⟩
  have hmem : ∀ s : ℤ, X.ϖ ^ (t / (e : ℤ)) • X.basis (res e t, ⟨0, hf⟩) ∈ 𝓛.lattice (s + t) ↔
      (1 : E) ∈ X.C s := by
    intro s
    rw [smul_basis_mem_iff, ← X.zpow_mul_mem_iff s (t / e) 1, mul_one,
      show s + t - ((res e t : ℕ) : ℤ) = s + e * (t / e) by linarith]
  refine ⟨X.ϖ ^ (t / (e : ℤ)) • X.basis (res e t, ⟨0, hf⟩), ?_, ?_⟩
  · have h1 := (hmem 0).2 X.one_mem
    rwa [zero_add] at h1
  · change X.eps t (X.ϖ ^ (t / (e : ℤ)) • X.basis (res e t, ⟨0, hf⟩)) ∉ 𝓛.lattice (t + 1)
    rw [eps_smul_basis, ite_eq_left hd, show t + 1 = 1 + t by ring, hmem]
    exact X.one_notMem

/-- The monomial elements of the translations stabilize the chain. -/
theorem monF_shift_mem_stabilizer [NeZero e] (a : ℤ) :
    X.monF (shift e a) ∈ 𝓛.stabilizer := by
  intro i
  refine ⟨i + a, ?_⟩
  refine (X.isMonomial (shift e a)).map_lattice_eq (Nat.pos_of_ne_zero (NeZero.ne e))
    (X.isMonomial_inv (shift e a)) (fun s => ?_)
  change i ≤ s ↔ i + a ≤ s + a
  omega

end BlockCoordinates

end Langlands.BushnellKutzko
