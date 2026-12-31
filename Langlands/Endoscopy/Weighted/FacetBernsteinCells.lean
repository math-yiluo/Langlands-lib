import Langlands.Endoscopy.Weighted.FacetBernsteinProducts

/-! # From double cosets to parabolic cells by contraction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Bernstein

open Filter Shimura Shimura.LevelHecke
open scoped Topology

variable {G W : Type*} [Group G] [Group W] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : CompactOpenLevel G} {c : G → W} {σ : W → G} {len : W → ℕ}
  {T : W → LevelHeckeAlgebra ℝ K.subgroup}

/-- The cell function records equality of double cosets. -/
def Labels (K : CompactOpenLevel G) (c : G → W) : Prop :=
  ∀ x y, c x = c y ↔ x ∈ DoubleCoset.doubleCoset y K.subgroup K.subgroup

omit [Group W] [IsTopologicalGroup G] in
theorem Labels.mul_right (hc : Labels K c) (x : G) {k : G} (hk : k ∈ K.subgroup) :
    c (x * k) = c x :=
  (hc _ _).mpr (DoubleCoset.mem_doubleCoset.mpr ⟨1, K.subgroup.one_mem, k, hk, by rw [one_mul]⟩)

omit [Group W] [IsTopologicalGroup G] in
theorem Labels.mul_left (hc : Labels K c) (x : G) {k : G} (hk : k ∈ K.subgroup) :
    c (k * x) = c x :=
  (hc _ _).mpr (DoubleCoset.mem_doubleCoset.mpr ⟨k, hk, 1, K.subgroup.one_mem, (mul_one _).symm⟩)

omit [IsTopologicalGroup G] in
theorem Labels.mem_of_one (hc : Labels K c) (h1 : c 1 = 1) {x : G} (hx : c x = 1) :
    x ∈ K.subgroup := by
  obtain ⟨k, hk, l, hl, e⟩ := DoubleCoset.mem_doubleCoset.mp ((hc x 1).mp (hx.trans h1.symm))
  rw [e, mul_one]
  exact K.subgroup.mul_mem hk hl

theorem Labels.reduced (hc : Labels K c) (hs : ∀ n, c (σ n) = n)
    (hT : ∀ g, T (c g) = doubleCoset K g)
    (hm : ∀ m n, len (m * n) = len m + len n → T m * T n = T (m * n))
    (x y : G) (h : len (c x * c y) = len (c x) + len (c y)) :
    c (x * y) = c x * c y ∧
      ∀ z, c z = c x → c (z⁻¹ * (x * y)) = c y → x⁻¹ * z ∈ K.subgroup := by
  have he := hm _ _ h
  rw [hT, hT, show T (c x * c y) = doubleCoset K (σ (c x * c y)) by
    simpa only [hs] using hT (σ (c x * c y))] at he
  obtain ⟨hp, hu⟩ := product_unique K he
  exact ⟨((hc _ _).mpr hp).trans (hs _), fun z hz hz' => hu z ((hc _ _).mp hz) ((hc _ _).mp hz')⟩

theorem Labels.step (hc : Labels K c) (hs : ∀ n, c (σ n) = n)
    (hT : ∀ g, T (c g) = doubleCoset K g) (x y : G)
    (h : ∃ r s : ℝ, T (c x) * T (c y) = r • T (c x * c y) + s • T (c x)) :
    c (x * y) = c x * c y ∨ c (x * y) = c x := by
  obtain ⟨r, s, he⟩ := h
  rw [hT, hT, show T (c x * c y) = doubleCoset K (σ (c x * c y)) by
    simpa only [hs] using hT (σ (c x * c y))] at he
  exact (product_support K he).imp (fun hp => ((hc _ _).mpr hp).trans (hs _)) (hc _ _).mpr

omit [IsTopologicalGroup G] in
/-- Multiplying on the right by a fixed cell can change the current label by
only finitely many right factors, uniformly in the current label. -/
theorem Labels.finite_right (hc : Labels K c) (hs : ∀ n, c (σ n) = n)
    (hm : ∀ x y, len (c x * c y) = len (c x) + len (c y) → c (x * y) = c x * c y)
    (hzero : ∀ m n, len n = 0 → len (m * n) = len m)
    {S : W → Prop} (hdesc : ∀ n, 0 < len n → ∃ m s, S s ∧ n = m * s ∧
      len m < len n ∧ len n = len m + len s)
    (hstep : ∀ x y, S (c y) → c (x * y) = c x * c y ∨ c (x * y) = c x)
    (n : W) : ∃ F : Set W, F.Finite ∧ ∀ x y, c y = n → ∃ m ∈ F, c (x * y) = c x * m := by
  classical
  induction n using WellFounded.induction (measure len).wf with
  | h n ih =>
    by_cases hn : len n = 0
    · refine ⟨{n}, Set.finite_singleton _, fun x y hy => ⟨n, rfl, ?_⟩⟩
      rw [← hy]
      exact hm x y (by rw [hy, hzero _ _ hn, hn, add_zero])
    obtain ⟨m, s, hS, rfl, hlt, he⟩ := hdesc n (Nat.pos_of_ne_zero hn)
    obtain ⟨F, hF, hf⟩ := ih m hlt
    refine ⟨F ∪ (fun z => z * s) '' F, hF.union (hF.image _), ?_⟩
    intro x y hy
    have hp : c (σ m * σ s) = m * s := by rw [hm _ _ (by rwa [hs, hs]), hs, hs]
    obtain ⟨k, hk, l, hl, rfl⟩ := DoubleCoset.mem_doubleCoset.mp ((hc _ _).mp (hy.trans hp.symm))
    obtain ⟨z, hz, hx⟩ := hf (x * k) (σ m) (hs m)
    rw [hc.mul_right _ hk] at hx
    rw [← mul_assoc, hc.mul_right _ hl, ← mul_assoc, ← mul_assoc]
    rcases hstep (x * k * σ m) (σ s) (by rwa [hs]) with h | h
    · exact ⟨z * s, Or.inr ⟨z, hz, rfl⟩, by rw [h, hx, hs, mul_assoc]⟩
    · exact ⟨z, Or.inl hz, h.trans hx⟩

/-- Apply a compactness criterion for a contracting parabolic to a finite
union of translates of `K`. No choice of a stationary label is needed. -/
theorem Labels.cover {P : Subgroup G} (hc : Labels K c) (σ : W → G) (D : ℕ → G)
    (hd : ∀ N m, c (D N * σ m) = c (D N) * m)
    (hfin : ∀ n, ∃ F : Set W, F.Finite ∧ ∀ x y, c y = n → ∃ m ∈ F, c (x * y) = c x * m)
    (hp : ∀ B : Set G, IsCompact B → (∀ᶠ N in atTop, ∃ z ∈ B, D N * z * (D N)⁻¹ ∈ K.subgroup) →
      ∃ z ∈ B, z ∈ P) (x : G) :
    ∃ p ∈ P, ∃ m, ∃ k ∈ K.subgroup, x = p * σ m * k := by
  obtain ⟨F, hF, hm⟩ := hfin (c x)
  let V (m : W) := (fun k => x * k * (σ m)⁻¹) '' (K.subgroup : Set G)
  have hV : IsCompact (⋃ m ∈ F, V m) := hF.isCompact_biUnion fun m _ =>
    K.isCompact.image (by fun_prop)
  have h : ∀ᶠ N in atTop, ∃ z ∈ ⋃ m ∈ F, V m, D N * z * (D N)⁻¹ ∈ K.subgroup := by
    refine Eventually.of_forall fun N => ?_
    obtain ⟨m, hmf, he⟩ := hm (D N) x rfl
    obtain ⟨a, ha, b, hb, he'⟩ := DoubleCoset.mem_doubleCoset.mp ((hc _ _).mp (he.trans (hd N m).symm))
    refine ⟨x * b⁻¹ * (σ m)⁻¹, Set.mem_iUnion₂.mpr ⟨m, hmf, _, K.subgroup.inv_mem hb, rfl⟩, ?_⟩
    rw [← mul_assoc (D N), ← mul_assoc (D N), he', mul_inv_cancel_right, ← mul_assoc a,
      mul_inv_cancel_right, mul_inv_cancel_right]
    exact ha
  obtain ⟨z, hz, hzp⟩ := hp _ hV h
  obtain ⟨m, _, k, hk, rfl⟩ := Set.mem_iUnion₂.mp hz
  exact ⟨_, hzp, m, k⁻¹, K.subgroup.inv_mem hk, by group⟩

/-- The contraction of parabolic elements towards the centralizer controls their
labels at large antidominant shifts. -/
theorem Labels.eventually_parabolic {P M : Subgroup G} (hc : Labels K c) (D : ℕ → G)
    (R : W → Prop) (hM : ∀ m ∈ M, R (c m)) (hD : ∀ m ∈ M, ∀ N, c (m * D N) = c (D N) * c m)
    (hp : ∀ p ∈ P, ∃ m ∈ M, Tendsto (fun N => D N * p * (D N)⁻¹) atTop (𝓝 m))
    (p : G) (h : p ∈ P) :
    ∃ b, R b ∧ ∀ᶠ N in atTop, c (D N * p) = c (D N) * b := by
  obtain ⟨m, hm, ht⟩ := hp p h
  refine ⟨c m, hM m hm, ?_⟩
  have ht' : Tendsto (fun N => D N * p * (D N)⁻¹ * m⁻¹) atTop (𝓝 1) := by
    simpa only [mul_inv_cancel] using ht.mul_const m⁻¹
  filter_upwards [ht' (K.openSubgroup.isOpen.mem_nhds K.openSubgroup.one_mem)] with N hN
  rw [← hD m hm N, ← hc.mul_left (m * D N) hN]
  congr 1
  group

omit [IsTopologicalGroup G] in
/-- If `u` belongs to the special compact and `u*a` is in the identity cell
for a dominant translation `a`, then `u` lies in the level and fixes `a K`.
The argument with `a = 1` gives the required intersection of the parabolic and
the special compact. -/
theorem Labels.translation_unique {P U : Subgroup G} (hc : Labels K c) (h1 : c 1 = 1)
    (D : ℕ → G) (R : W → Prop)
    (hp : ∀ p ∈ P, ∃ b, R b ∧ ∀ᶠ N in atTop, c (D N * p) = c (D N) * b)
    (hu : ∀ u ∈ U, ∀ N, c (D N * u) = c (D N) * c u)
    (hm : ∀ x y, len (c x * c y) = len (c x) + len (c y) →
      c (x * y) = c x * c y ∧ ∀ z, c z = c x → c (z⁻¹ * (x * y)) = c y → x⁻¹ * z ∈ K.subgroup)
    (a : G) (hi : c a⁻¹ = (c a)⁻¹)
    (hsep : ∀ u ∈ U, ∀ b, R b → c u = b * (c a)⁻¹ → c u = 1)
    (hlen : ∀ b, R b → ∀ᶠ N in atTop,
      len (c (D N) * b * (c a)⁻¹) = len (c (D N) * b) + len (c a)⁻¹)
    (ha : ∀ N, c (D N * a) = c (D N) * c a)
    (u : G) (hu' : u ∈ U) (hcell : ∃ p ∈ P, ∃ k ∈ K.subgroup, u * a = p * k) :
    u ∈ K.subgroup ∧ a⁻¹ * u * a ∈ K.subgroup := by
  obtain ⟨p, hpm, k, hk, he⟩ := hcell
  obtain ⟨b, hb, hpb⟩ := hp p hpm
  obtain ⟨N, hN, hL⟩ := (hpb.and (hlen b hb)).exists
  have hxa : c (D N * u * a) = c (D N) * b := by
    rw [mul_assoc, he, ← mul_assoc, hc.mul_right _ hk, hN]
  have hred := hm (D N * u * a) a⁻¹ (by rw [hxa, hi]; exact hL)
  have hw : c u = b * (c a)⁻¹ := by
    have h := hred.1
    rw [mul_inv_cancel_right, hu u hu' N, hxa, hi, mul_assoc] at h
    exact mul_left_cancel h
  have hcu := hsep u hu' b hb hw
  have hku := hc.mem_of_one h1 hcu
  have hba : b = c a := by
    rw [hcu, eq_comm, mul_inv_eq_one] at hw
    exact hw
  refine ⟨hku, ?_⟩
  have hred' := hm (D N * a) (a⁻¹ * u) (by
    rw [ha, hc.mul_right _ hku, hi]
    rw [hba] at hL
    exact hL)
  have hz := hred'.2 (D N * u * a) (by rw [hxa, ha, hba]) (by
    rw [hc.mul_right _ hku, show (D N * u * a)⁻¹ * (D N * a * (a⁻¹ * u)) = a⁻¹ by group])
  rwa [show (D N * a)⁻¹ * (D N * u * a) = a⁻¹ * u * a by group] at hz

end Langlands.Endoscopy.Weighted.Facet.Bernstein
