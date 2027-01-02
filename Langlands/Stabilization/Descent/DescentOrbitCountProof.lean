import Langlands.Stabilization.Descent.DescentOrbitCount

/-! # Coverage by signed twist orbits at equality -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters TwistedElliptic.EndoscopicTorus
open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound DescentRank DescentStrict DescentGeometry

namespace OrbitCount

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
  {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
  {W : Row P p T} {i : Vertex B} {D : Cycle W i} {k : Kind}

local notation "Ω" => W.frame.T.OrbitRoot

private theorem period (x : Ω) : x.toRoot.period = Function.minimalPeriod W.twist x := by
  rw [W.geom.period_eq]
  exact minimalPeriod_of_semiconj W.index.symm.injective
    (w := W.geom.twist.σ) (fun _ => W.index.symm_apply_apply _) x

private theorem index_pow (x : Ω) (n : ℕ) :
    W.index.symm ((W.twist ^ n) x) = (W.geom.twist.σ ^ n) (W.index.symm x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]
    exact W.index.symm_apply_apply _

private theorem pairing (x y : Ω) :
    W.cartan x y = W.geom.P.pairing (W.index.symm x) (W.index.symm y) := by
  change _ = W.geom.P.toLinearMap (W.geom.P.root (W.geom.idx x.toRoot))
    (W.geom.P.coroot (W.geom.idx y.toRoot))
  rw [W.geom.root_idx, W.geom.coroot_idx, W.geom.toLinearMap_eq]
  rfl

/-- Read the short-root test entirely in the absolute Cartan matrix of the row. -/
private theorem short_test (x : Ω) : x.toRoot.Short ↔
    ∑ n ∈ Finset.range (Function.minimalPeriod W.twist x), W.cartan x ((W.twist ^ n) x) = 1 := by
  rw [W.geom.short_iff, W.geom.twist.S_eq, ← period (W := W), W.geom.period_eq]
  apply Iff.of_eq
  apply congrArg (· = (1 : ℤ))
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [pairing, index_pow]
  rfl

private theorem commute (hW : W.Realized) (σ : Gal F) : Commute (W.gal σ) W.twist :=
  Equiv.ext (hW.commute σ)

private theorem gal_short (hW : W.Realized) (σ : Gal F) (x : Ω) :
    (W.gal σ x).toRoot.Short ↔ x.toRoot.Short := by
  rw [short_test (W := W), short_test (W := W),
    minimalPeriod_of_semiconj (W.gal σ).injective (hW.commute σ) x]
  apply Iff.of_eq
  apply congrArg (· = (1 : ℤ))
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Equiv.Perm.mul_apply, ← ((commute hW σ).pow_right n).eq,
    Equiv.Perm.mul_apply, hW.gal_cartan]

private theorem no_short (hW : W.Realized) (hD : D.Valid) (hR : D.ReturnBounds)
    (hs : D.R.Saturated k A.X.dimSC) (x : Ω) : ¬ x.toRoot.Short := by
  have hne : ∀ m, D.R.host ≠ .evenA m := by
    intro m he
    have hf := hs.2.2.2.2
    rw [he] at hf
    cases k <;> contradiction
  obtain ⟨σ, y, hy, rfl⟩ := hD.transitive hs x
  exact fun h => hR.ordinary hne ⟨y, hy⟩ ((gal_short hW σ y).mp h)

private theorem no_long (h : ∀ x : Ω, ¬ x.toRoot.Short) (x : Ω) : ¬ x.toRoot.Long := by
  intro hx
  obtain ⟨j, hj, _⟩ := (W.geom.long_iff _).mp hx
  exact h _ ((W.geom.short_orbitOf j).mpr hj)

private theorem scale_period (hW : W.Realized) (h : ∀ x : Ω, ¬ x.toRoot.Short)
    (j : B.datum.I) : T.b j = (Function.minimalPeriod W.twist (W.ambient j) : ℚ) := by
  rw [hW.scale, period (W := W), Root.scale, ite_eq_right (h _), Nat.cast_one, mul_one]

omit [NumberField F] in
private theorem lower_scale {a : ℚ} (hn : Numbered T i a k) : ∃ j, T.b j = a := by
  cases k with
  | identity => contradiction
  | BC n =>
    obtain ⟨hn, e, _, _, he⟩ := hn
    let x : Fin n := ⟨0, by omega⟩
    exact ⟨(e x).val.val, (he x).trans (ite_eq_right (by dsimp [x]; omega))⟩
  | CB n =>
    obtain ⟨hn, e, _, _, he⟩ := hn
    let x : Fin n := ⟨n - 1, by omega⟩
    exact ⟨(e x).val.val, (he x).trans (ite_eq_left (by dsimp [x]; omega))⟩
  | F4 =>
    obtain ⟨e, _, _, he⟩ := hn
    exact ⟨(e 0).val.val, (he 0).trans (ite_eq_left (by decide))⟩
  | G2 =>
    obtain ⟨e, _, _, he⟩ := hn
    exact ⟨(e 0).val.val, (he 0).trans (ite_eq_left (by decide))⟩

/-- Saturation makes every twist translate of the selected factor equal to itself. -/
private theorem in_factor (hD : D.Valid) (hs : D.R.Saturated k A.X.dimSC)
    (j : B.datum.I) (hj : j ∈ signedComponent i) (n : ℕ) :
    (W.twist ^ n) (W.ambient j) ∈ D.factor := by
  let : Finite Ω := Finite.of_equiv _ W.index
  have fixed (m : ℕ) := (hD.period m).mpr (by rw [hs.2.2.1]; exact one_dvd _)
  have h := hD.signed j hj
  rw [hD.cycle] at h
  obtain ⟨x, hx, m, hm⟩ := h
  obtain ⟨l, hl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr
    (show W.twist ^ m ∈ Subgroup.zpowers W.twist from ⟨m, rfl⟩))
  have hj' : W.ambient j ∈ D.factor := (fixed l).le ⟨x, hx, by rw [hl, hm]⟩
  exact (fixed n).le ⟨_, hj', rfl⟩

private theorem same_index (hW : W.Realized) {j l : B.datum.I} {m n : ℕ}
    (h : (W.twist ^ m) (W.ambient j) = (W.twist ^ n) (W.ambient l)) : j = l := by
  apply hW.left_inj j l (-(n : ℤ) + m)
  rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast, Equiv.Perm.mul_apply, h,
    ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

/-- Use one lift at the smaller scale and the first `r` at the larger one. -/
private theorem cover_factor (hW : W.Realized) (hD : D.Valid)
    (hs : D.R.Saturated k A.X.dimSC) (h : ∀ x : Ω, ¬ x.toRoot.Short)
    {a : ℚ} (ha : 0 < a) (hn : Numbered T i a k) {r : ℕ} (hr : 1 < r)
    (hc : Nat.card D.factor ≤ rootCount T i a + rootCount T i (r * a) * r) :
    ∀ x ∈ D.factor, x ∈ W.left := by
  let : Finite Ω := Finite.of_equiv _ W.index
  have ha1 : 1 ≤ a := by
    obtain ⟨j, hj⟩ := lower_scale hn
    rw [← hj, scale_period hW h] at ha ⊢
    exact_mod_cast (show 1 ≤ Function.minimalPeriod W.twist (W.ambient j) by exact_mod_cast ha)
  let J (b : ℚ) := {j : B.datum.I // j ∈ signedComponent i ∧ T.b j = b}
  let f (j : J a) : D.factor := ⟨_, in_factor hD hs j.val j.property.1 0⟩
  let g (y : J (r * a) × Fin r) : D.factor :=
    ⟨_, in_factor hD hs y.1.val y.1.property.1 y.2.val⟩
  have len (j : J (r * a)) : r ≤ Function.minimalPeriod W.twist (W.ambient j.val) := by
    have hle : (r : ℚ) ≤ T.b j.val := by
      rw [j.property.2]
      exact le_mul_of_one_le_right (by positivity) ha1
    rw [scale_period hW h] at hle
    exact_mod_cast hle
  have hinj : Function.Injective (Sum.elim f g) := by
    refine Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩
    · intro j l he
      exact Subtype.ext (same_index hW (m := 0) (n := 0) (congrArg Subtype.val he))
    · rintro ⟨j, m⟩ ⟨l, n⟩ he
      have eq : (W.twist ^ m.val) (W.ambient j.val) = (W.twist ^ n.val) (W.ambient l.val) :=
        congrArg Subtype.val he
      have hj : j = l := Subtype.ext (same_index hW eq)
      subst l
      rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow] at eq
      have heq := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
        (m.isLt.trans_le (len j)) (n.isLt.trans_le (len j))).mp eq
      exact Prod.ext rfl (Fin.ext heq)
    · rintro j ⟨l, n⟩ he
      have eq : j.val = l.val := same_index hW (m := 0) (n := n.val) (congrArg Subtype.val he)
      have hne : a < (r : ℚ) * a := lt_mul_of_one_lt_left ha (by exact_mod_cast hr)
      exact hne.ne (j.property.2.symm.trans ((congrArg T.b eq).trans l.property.2))
  have hcard : Nat.card D.factor ≤ Nat.card (J a ⊕ (J (r * a) × Fin r)) := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_fin]
    exact hc
  intro x hx
  obtain ⟨u, hu⟩ := (hinj.bijective_of_nat_card_le hcard).2 ⟨x, hx⟩
  apply (hW.left_iff x).mpr
  rcases u with j | ⟨j, n⟩
  · exact ⟨j.val, 0, by rw [zpow_zero]; exact congrArg Subtype.val hu⟩
  · exact ⟨j.val, n.val, by rw [zpow_natCast]; exact congrArg Subtype.val hu⟩

/-- In each full shape, the two signed counts, weighted by `1` and `r`,
account for at least the dimension less the number of simple roots. -/
private theorem factor_bound {I : Type} {C : I → I → ℤ} {o d : ℕ} {H : Shape}
    {c : ℚ → ℕ} {a : ℚ} (hf : Full k H) (hshape : HasShape C o H)
    (hd : d + Nat.card I = H.dim) (hc : EnoughRoots c a k) :
    ∃ r : ℕ, 1 < r ∧ d ≤ c a + c (r * a) * r := by
  cases k <;> cases H <;> simp only [Full] at hf
  · obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨_, ⟨e, _⟩, _⟩ := hshape
    rw [Nat.card_eq_of_equiv_fin e] at hd
    refine ⟨2, by decide, ?_⟩
    norm_num [Shape.dim, EnoughRoots] at hd hc ⊢
    omega
  · rename_i n m
    subst m
    obtain ⟨_, ⟨e, _⟩, _⟩ := hshape
    rw [Nat.card_eq_of_equiv_fin e, Shape.dim,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      show (n + 1) * (2 * n + 1) = 2 * n ^ 2 + 3 * n + 1 by ring] at hd
    refine ⟨2, by decide, ?_⟩
    rw [EnoughRoots, Nat.mul_sub, Nat.mul_one, show 2 * n * n = 2 * n ^ 2 by ring] at hc
    norm_num
    omega
  · rename_i n m
    subst m
    obtain ⟨_, ⟨e, _⟩, _⟩ := hshape
    rw [Nat.card_eq_of_equiv_fin e, Shape.dim] at hd
    refine ⟨2, by decide, ?_⟩
    rw [EnoughRoots, Nat.mul_sub, Nat.mul_one, show 2 * n * n = 2 * n ^ 2 by ring] at hc
    norm_num
    omega
  · obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨hm, _⟩ := hshape
    omega
  · obtain ⟨⟨e, _⟩, _⟩ := hshape
    rw [Nat.card_eq_of_equiv_fin e] at hd
    refine ⟨2, by decide, ?_⟩
    norm_num [Shape.dim, EnoughRoots] at hd hc ⊢
    omega
  · obtain ⟨⟨e, _⟩, _⟩ := hshape
    rw [Nat.card_eq_of_equiv_fin e] at hd
    refine ⟨3, by decide, ?_⟩
    norm_num [Shape.dim, EnoughRoots] at hd hc ⊢
    omega

private theorem gal_left (hW : W.Realized) (σ : Gal F) (x : Ω) (hx : x ∈ W.left) :
    W.gal σ x ∈ W.left := by
  obtain ⟨j, n, rfl⟩ := (hW.left_iff x).mp hx
  obtain ⟨m, hm⟩ := hW.gal_left σ j
  apply (hW.left_iff _).mpr
  refine ⟨(B.pin.galoisAction σ).indexEquiv j, n + m, ?_⟩
  rw [zpow_add, Equiv.Perm.mul_apply, hm, ← Equiv.Perm.mul_apply,
    ← ((commute hW σ).zpow_right n).eq, Equiv.Perm.mul_apply]

end OrbitCount

open OrbitCount

/-- Saturation and the two signed-root counts give type 1 and coverage on the whole row. -/
theorem descentOrbitCount : DescentOrbitCountStatement := by
  intro F _ _ V A P p G B T W i D a k hW hD hR ha hn hc hs
  have h := no_short hW hD hR hs
  obtain ⟨r, hr, hbound⟩ := factor_bound hs.2.2.2.2 hD.shape hD.dim hc
  have cover := cover_factor hW hD hs h ha hn hr hbound
  intro x
  refine ⟨⟨no_long (W := W) h x, h x⟩, (hW.left_iff x).mp ?_⟩
  obtain ⟨σ, y, hy, rfl⟩ := hD.transitive hs x
  exact gal_left hW σ y (cover y hy)

end Langlands.Stabilization.Descent
