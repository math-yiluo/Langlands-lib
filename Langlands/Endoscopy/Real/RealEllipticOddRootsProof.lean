import Langlands.Endoscopy.Real.RealEllipticOddRootsStatement

/-! # A basis of the skew centralizer from the two odd sign blocks -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticPlanes EllipticInvolution

namespace EllipticOddRoots

variable {m : ℕ} {r : PairSigns m}

/- There is one final axis per sign, even if no ordinary plane has that sign. -/
private abbrev Axis (m : ℕ) := (Fin m × Bool) ⊕ ℤˣ

private def label (r : PairSigns m) : Line m → Axis m
  | .inl p => .inl p
  | .inr i => .inr (r (some i))

private def color (r : PairSigns m) : Axis m → ℤˣ
  | .inl (i, _) => r (some i)
  | .inr t => t

private def scalar (t : ℤˣ) : ℂ := ((t : ℤ) : ℂ)

private theorem scalar_injective : Function.Injective scalar := by
  intro a b h
  exact Units.ext (Int.cast_injective (α := ℂ) h)

private theorem scalar_sq (t : ℤˣ) : scalar t * scalar t = 1 := by
  rcases Int.units_eq_one_or t with h|h <;> simp [scalar, h]

/- The B-duals of the ordinary axes and of (1, c*t) on the final plane. -/
private def dual (r : PairSigns m) : Axis m → Pairs m
  | .inl (i, true) => Pi.single (some i) (0, 1)
  | .inl (i, false) => Pi.single (some i) (1, 0)
  | .inr t => Pi.single none (sign r none * scalar t / 2, 1 / 2)

private theorem twist_dual (r : PairSigns m) (a : Axis m) :
    EllipticInvolution.twist r (dual r a) = scalar (color r a) • dual r a := by
  rcases a with ⟨i, _|_⟩|t
  · exact twist_line r (.inl (i, true))
  · exact twist_line r (.inl (i, false))
  funext j
  rw [twist_apply, Pi.smul_apply]
  cases j with
  | some j => simp [dual, lastSwap]
  | none =>
    apply Prod.ext <;> simp [dual, lastSwap, color]
    · linear_combination -(sign r none / 2) * scalar_sq t
    · linear_combination (scalar t / 2) * sign_sq r none

private theorem final_pair (r : PairSigns m) (t u : ℤˣ) :
    sign r none * scalar t / 2 * (sign r none * scalar u) + 1 / 2 =
      if t = u then 1 else 0 := by
  calc
    _ = (scalar t * scalar u + 1) / 2 := by
      linear_combination (scalar t * scalar u / 2) * sign_sq r none
    _ = _ := by
      rcases Int.units_eq_one_or t with h|h <;> rcases Int.units_eq_one_or u with k|k <;>
        norm_num [h, k, scalar]

private theorem dual_line (r : PairSigns m) (a : Axis m) (l : Line m) :
    cross (dual r a) (line r l) = if a = label r l then 1 else 0 := by
  rcases a with ⟨i, _|_⟩|t <;> rcases l with ⟨j, _|_⟩|j <;>
    simp [dual, line, label, cross_single, Pi.single_apply] <;>
    try split <;> simp_all
  rw [← one_div]
  exact final_pair r t (r (some j))

private theorem dual_separates (r : PairSigns m) {x : Pairs m}
    (h : ∀ a, cross (dual r a) x = 0) : x = 0 := by
  funext j
  cases j with
  | some i =>
    apply Prod.ext
    · simpa [dual, cross_single] using h (.inl (i, true))
    · simpa [dual, cross_single] using h (.inl (i, false))
  | none =>
    have hp := h (.inr 1)
    have hn := h (.inr (-1))
    simp [dual, cross_single, scalar] at hp hn
    apply Prod.ext
    · change (x none).1 = 0
      linear_combination hp + hn
    · change (x none).2 = 0
      have hz : sign r none * (x none).2 = 0 := by linear_combination hp - hn
      exact (mul_eq_zero.mp hz).resolve_left (sign_ne_zero r none)

private def ends (j : Slot r) : Axis m × Axis m :=
  (label r (legs j).1, label r (legs j).2)

/- No two slots describe the same unordered pair. The order records the wedge sign. -/
private theorem ends_unique (j k : Slot r) :
    (ends j = ends k ↔ j = k) ∧ ends j ≠ (ends k).swap := by
  rcases j with i | (⟨(⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩)|i,_⟩ | ⟨(⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩)|i,_⟩) <;>
    rcases k with k | (⟨(⟨⟨k,l⟩,g⟩|⟨⟨k,l⟩,g⟩)|k,_⟩ | ⟨(⟨⟨k,l⟩,g⟩|⟨⟨k,l⟩,g⟩)|k,_⟩) <;>
    simp [ends, legs, label, Prod.ext_iff, and_comm] <;> grind

private def Covered (r : PairSigns m) (a b : Axis m) : Prop :=
  ∃ j : Slot r, ends j = (a, b) ∨ ends j = (b, a)

private theorem Covered.symm {a b : Axis m} (h : Covered r a b) : Covered r b a := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, hj.symm⟩

private theorem long_covered {i j : Fin m} (h : i < j) (s : r (some i) = r (some j))
    (u v : Bool) : Covered r (.inl (i,u)) (.inl (j,v)) := by
  let p : EllipticDiscriminant.Increasing m := ⟨(i,j),h⟩
  cases u <;> cases v
  · exact ⟨.inr (.inl ⟨.inl (.inr p), s.symm⟩), .inl rfl⟩
  · exact ⟨.inr (.inl ⟨.inl (.inl p), s⟩), .inr rfl⟩
  · exact ⟨.inr (.inr ⟨.inl (.inl p), s⟩), .inr rfl⟩
  · exact ⟨.inr (.inr ⟨.inl (.inr p), s.symm⟩), .inl rfl⟩

private theorem short_covered (r : PairSigns m) (i : Fin m) (u : Bool) :
    Covered r (.inl (i,u)) (.inr (r (some i))) := by
  cases u
  · exact ⟨.inr (.inl ⟨.inr i, rfl⟩), .inl rfl⟩
  · exact ⟨.inr (.inr ⟨.inr i, rfl⟩), .inl rfl⟩

private theorem covered {a b : Axis m} (hab : a ≠ b) (s : color r a = color r b) :
    Covered r a b := by
  rcases a with ⟨i,u⟩|t <;> rcases b with ⟨j,v⟩|w <;> simp only [color] at s
  · rcases lt_trichotomy i j with h|rfl|h
    · exact long_covered h s u v
    · cases u <;> cases v
      · exact (hab rfl).elim
      · exact ⟨.inl i, .inr rfl⟩
      · exact ⟨.inl i, .inl rfl⟩
      · exact (hab rfl).elim
    · exact (long_covered h s.symm v u).symm
  · subst w
    exact short_covered r i u
  · subst t
    exact (short_covered r j v).symm
  · exact (hab (congrArg Sum.inr s)).elim

/- The alternating form attached to X, evaluated on dual axes. -/
private def entry (X : skewCentralizer r) (a b : Axis m) : ℂ :=
  cross (dual r a) (X.val (dual r b))

private theorem entry_skew (X : skewCentralizer r) (a b : Axis m) :
    entry X a b + entry X b a = 0 := X.property.1 _ _

private theorem entry_mixed (X : skewCentralizer r) {a b : Axis m}
    (h : color r a ≠ color r b) : entry X a b = 0 := by
  have e := twist_isometry r (dual r a) (EllipticInvolution.twist r (X.val (dual r b)))
  rw [twist_twice, twist_dual, cross_comm _ (X.val _), cross_smul, cross_comm (X.val _),
    X.property.2, twist_dual, map_smul, cross_smul] at e
  have hz : (scalar (color r a) - scalar (color r b)) * entry X a b = 0 := by
    rw [sub_mul]
    exact sub_eq_zero.mpr e
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (scalar_injective.ne h))

private def coords (r : PairSigns m) : skewCentralizer r →ₗ[ℂ] (Slot r → ℂ) where
  toFun X j := entry X (ends j).1 (ends j).2
  map_add' _ _ := funext fun _ => cross_add _ _ _
  map_smul' c _ := funext fun _ => cross_smul c _ _

private theorem coords_injective (r : PairSigns m) : Function.Injective (coords r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hX
  have hz (a b : Axis m) : entry X a b = 0 := by
    by_cases h : a = b
    · subst b
      exact (mul_eq_zero.mp ((two_mul _).trans (entry_skew X a a))).resolve_left two_ne_zero
    by_cases s : color r a = color r b
    · obtain ⟨j, hj⟩ := covered h s
      have he : entry X (ends j).1 (ends j).2 = 0 := congrFun hX j
      rcases hj with hj | hj <;> rw [hj] at he
      · exact he
      · change entry X b a = 0 at he
        simpa only [he, add_zero] using entry_skew X a b
    · exact entry_mixed X s
  have kill (b : Axis m) : X.val (dual r b) = 0 := dual_separates r fun a => hz a b
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply dual_separates r
  intro a
  have e := X.property.1 (dual r a) x
  simpa [kill, cross] using e

private theorem delta_mul (a b u v : Axis m) :
    (if b = v then (1 : ℂ) else 0) * (if a = u then 1 else 0) =
      if (a,b) = (u,v) then 1 else 0 := by
  by_cases h : a = u <;> simp [h]

private theorem coords_generator (k : Slot r) : coords r (generator k) = Pi.single k 1 := by
  funext j
  change cross (dual r (ends j).1) (wedgeOp (line r (legs k).1) (line r (legs k).2)
    (dual r (ends j).2)) = _
  have sub (x y z : Pairs m) : cross x (y - z) = cross x y - cross x z :=
    map_sub (pairing x) y z
  rw [wedge_apply, sub, cross_smul, cross_smul, cross_comm (line r _) (dual r _),
    cross_comm (line r _) (dual r _), dual_line, dual_line, dual_line, dual_line,
    delta_mul, delta_mul, Prod.mk.eta, Pi.single_apply]
  change (if ends j = ends k then (1 : ℂ) else 0) -
    (if ends j = (ends k).swap then 1 else 0) = _
  simp only [ite_eq_right (ends_unique j k).2, sub_zero, (ends_unique j k).1]

private theorem coords_surjective (r : PairSigns m) : Function.Surjective (coords r) := by
  intro x
  refine ⟨∑ k, x k • generator k, ?_⟩
  rw [map_sum]
  funext j
  simp [map_smul, coords_generator, Finset.sum_apply, Pi.single_apply]

end EllipticOddRoots

open EllipticOddRoots

/-- The toral operators and all signed root operators form the prescribed eigenbasis. -/
theorem realEllipticOddRoots : RealEllipticOddRootsStatement := by
  intro m r
  let e := LinearEquiv.ofBijective (coords r) ⟨coords_injective r, coords_surjective r⟩
  refine ⟨Module.Basis.ofEquivFun e, fun j => ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  exact (congrArg e.symm (coords_generator j).symm).trans (e.symm_apply_apply (generator j))

end Langlands.Endoscopy.Real
