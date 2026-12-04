import Langlands.Covering.KazhdanPatterson.TypeASteinbergFamily

/-!
# Steinberg relations for torus-equivariant additive lifts through a central extension

Let `Ψ : E →* G` be a homomorphism of groups whose kernel is central, and let `p` be a family in
`G` indexed by the roots of `typeASteinbergData r` (`r ≠ 1`) that satisfies the Steinberg
relations. Suppose that `y` is a family in `E` lifting `p`, additive in the parameter, and
equivariant for a supply of elements of `E` acting on the family as the diagonal torus does:
for every `δ : Fin (r + 1) → Fˣ` some `g` conjugates `y_{ij}(t)` to `y_{ij}(δ_i δ_j⁻¹ t)`. If the
field has an element other than `0` and `1`, then `y` satisfies the Steinberg relations.

Since the kernel of `Ψ` is central, changing the two lifts by central elements does not change
their commutator. The commutator is compared with the expected lift: the *correction*, the
commutator times the inverse of the expected lift, maps to `1` in `G` and is therefore central.
For pairs of roots `(i, j)`, `(k, l)` with `j ≠ k` and `l ≠ i`, for which the relations (B)
prescribe the commutator `1`, the correction is the commutator `[y_{ij}(t), y_{kl}(u)]` itself
(`commutator_lift_eq_one`); for consecutive roots `(i, j)`, `(j, l)` it is
`[y_{ij}(t), y_{jl}(u)] y_{il}(tu)⁻¹` (`commutator_lift_consec`). The remaining case `l = i`
is the consecutive case with the two roots exchanged, by inverting the commutator. In both
cases the correction is additive in `t` and invariant under replacing `t` by `s t` for some
`s ≠ 1` (conjugate by a torus element and use centrality), hence trivial (`eq_one_of_scale`). This is the argument of
Steinberg, *Lectures on Chevalley Groups*, §7, proof of Theorem 10, for the type A relations.
-/

namespace Langlands.KazhdanPatterson.TypeALifting

open Covering.BrylinskiDeligne TypeAFamily
open scoped commutatorElement

variable {F : Type*} [Field F] {r : ℕ} {E G : Type*} [Group E] [Group G]
variable {Ψ : E →* G} {p : TypeARoot (r + 1) → F → G} {y : TypeARoot (r + 1) → F → E}

/-- The hypotheses on the lifted family. -/
structure LiftData (Ψ : E →* G) (p : TypeARoot (r + 1) → F → G)
    (y : TypeARoot (r + 1) → F → E) : Prop where
  rel : (typeASteinbergData r).SatisfiesSteinbergRelations p
  central : ∀ z, Ψ z = 1 → z ∈ Subgroup.center E
  lift : ∀ α t, Ψ (y α t) = p α t
  add : ∀ α s t, y α s * y α t = y α (s + t)
  torus : ∀ δ : Fin (r + 1) → Fˣ, ∃ g : E,
    ∀ α t, g * y α t * g⁻¹ = y α ((δ α.val.1 : F) / δ α.val.2 * t)

variable (h : LiftData Ψ p y)
include h

theorem x_lift (i j : Fin (r + 1)) (t : F) : Ψ (x y i j t) = x p i j t := by
  by_cases hij : i = j
  · subst hij; rw [x_self, x_self, map_one]
  · rw [x_of_ne hij, x_of_ne hij, h.lift]

theorem x_add' (i j : Fin (r + 1)) (s t : F) : x y i j s * x y i j t = x y i j (s + t) := by
  by_cases hij : i = j
  · subst hij; simp [x_self]
  · simp only [x_of_ne hij]; exact h.add _ s t

theorem x_torus (δ : Fin (r + 1) → Fˣ) : ∃ g : E,
    ∀ i j t, g * x y i j t * g⁻¹ = x y i j ((δ i : F) / δ j * t) := by
  obtain ⟨g, hg⟩ := h.torus δ
  refine ⟨g, fun i j t => ?_⟩
  by_cases hij : i = j
  · subst hij; simp [x_self]
  · rw [x_of_ne hij, x_of_ne hij, hg]

omit [Group G] h in
/-- An additive function into a group that is invariant under multiplying the argument by some
`s ≠ 1` is trivial. -/
theorem eq_one_of_scale {c : F → E}
    (hadd : ∀ t t', c (t + t') = c t * c t') {s : F} (hs : s ≠ 1)
    (hscale : ∀ t, c (s * t) = c t) (t : F) : c t = 1 := by
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  let t₀ := t / (s - 1)
  have ht : (s - 1) * t₀ = t := by simp only [t₀]; field_simp
  have h₁ : c (s * t₀) = c t₀ * c ((s - 1) * t₀) := by
    rw [← hadd]; congr 1; ring
  rw [hscale, ht] at h₁
  exact (mul_eq_left.mp h₁.symm)

/-- For roots `(i, j)` and `(k, l)` with `j ≠ k` and `l ≠ i`, for which the relations (B)
prescribe the trivial commutator, the lifts commute. -/
theorem commutator_lift_eq_one (hr : r ≠ 1) {i j k l : Fin (r + 1)} (hjk : j ≠ k) (hli : l ≠ i)
    {s : F} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (t u : F) : ⁅x y i j t, x y k l u⁆ = 1 := by
  by_cases hij : i = j
  · subst hij; rw [x_self, commutatorElement_one_left]
  by_cases hkl : k = l
  · subst hkl; rw [x_self, commutatorElement_one_right]
  by_cases hsame : k = i ∧ l = j
  · obtain ⟨rfl, rfl⟩ := hsame
    rw [commutatorElement_eq_one_iff_mul_comm, x_add' h, x_add' h, add_comm]
  let c : F → E := fun t => ⁅x y i j t, x y k l u⁆
  have hcen (t : F) : c t ∈ Subgroup.center E := by
    apply h.central
    simp only [c, map_commutatorElement, x_lift h]
    exact commutatorElement_eq_one_iff_commute.mpr (x_commute h.rel hr hjk hli t u)
  have hadd (t t' : F) : c (t + t') = c t * c t' := by
    simp only [c]
    rw [← x_add' h, commutator_mul_left_of_mem_center (hcen t')]
    exact Subgroup.mem_center_iff.mp (hcen t) _
  let su : Fˣ := Units.mk0 s hs0
  have hscale : ∀ t, c (s * t) = c t := by
    by_cases hki : k ≠ i
    · obtain ⟨g, hg⟩ := x_torus h (fun m => if m = i then su else 1)
      intro t
      have e := conj_eq_of_mem_center (hcen t) g
      simp only [c, map_commutatorElement, MulAut.conj_apply, hg] at e
      simpa [su, Ne.symm hij, hki, hli] using e
    · push Not at hki
      subst hki
      have hlj : l ≠ j := fun hlj => hsame ⟨rfl, hlj⟩
      obtain ⟨g, hg⟩ := x_torus h (fun m => if m = j then su⁻¹ else 1)
      intro t
      have e := conj_eq_of_mem_center (hcen t) g
      simp only [c, map_commutatorElement, MulAut.conj_apply, hg] at e
      simpa [su, hij, hlj] using e
  exact eq_one_of_scale hadd hs1 hscale t

/-- Lifts of consecutive root elements satisfy the commutator relation. -/
theorem commutator_lift_consec (hr : r ≠ 1) {i j l : Fin (r + 1)} (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) {s : F} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (t u : F) :
    ⁅x y i j t, x y j l u⁆ = x y i l (t * u) := by
  let c : F → E := fun t => ⁅x y i j t, x y j l u⁆ * (x y i l (t * u))⁻¹
  have hcen (t : F) : c t ∈ Subgroup.center E := by
    apply h.central
    simp only [c, map_mul, map_inv, map_commutatorElement, x_lift h,
      x_commutator h.rel hr hij hjl hil, mul_inv_cancel]
  have hc (t : F) : ⁅x y i j t, x y j l u⁆ = c t * x y i l (t * u) := by
    simp only [c, inv_mul_cancel_right]
  have hcomm (t t' : F) : x y i j t * x y i l t' * (x y i j t)⁻¹ = x y i l t' := by
    have := commutator_lift_eq_one h hr (Ne.symm hij) hil.symm hs0 hs1 t t'
    rw [commutatorElement_def] at this
    calc x y i j t * x y i l t' * (x y i j t)⁻¹
        = x y i j t * x y i l t' * (x y i j t)⁻¹ * (x y i l t')⁻¹ * x y i l t' := by group
      _ = x y i l t' := by rw [this, one_mul]
  have hcz (z a b : E) (hz : z ∈ Subgroup.center E) : a * (z * b) * a⁻¹ = z * (a * b * a⁻¹) := by
    rw [← mul_assoc a z b, Subgroup.mem_center_iff.mp hz a]; simp only [mul_assoc]
  have hadd (t t' : F) : c (t + t') = c t * c t' := by
    have key : ⁅x y i j (t + t'), x y j l u⁆ = c t' * c t * x y i l ((t + t') * u) := by
      calc ⁅x y i j (t + t'), x y j l u⁆
          = x y i j t * ⁅x y i j t', x y j l u⁆ * (x y i j t)⁻¹ * ⁅x y i j t, x y j l u⁆ := by
            rw [← x_add' h]; simp only [commutatorElement_def]; group
        _ = c t' * x y i l (t' * u) * (c t * x y i l (t * u)) := by
            rw [hc t', hc t, hcz _ _ _ (hcen t'), hcomm]
        _ = c t' * (x y i l (t' * u) * c t) * x y i l (t * u) := by simp only [mul_assoc]
        _ = c t' * (c t * x y i l (t' * u)) * x y i l (t * u) := by
            rw [Subgroup.mem_center_iff.mp (hcen t)]
        _ = c t' * c t * (x y i l (t' * u) * x y i l (t * u)) := by simp only [mul_assoc]
        _ = c t' * c t * x y i l ((t + t') * u) := by
            rw [x_add' h]; congr 2; ring
    have hct : c (t + t') = c t' * c t := by
      show ⁅x y i j (t + t'), x y j l u⁆ * (x y i l ((t + t') * u))⁻¹ = c t' * c t
      rw [key, mul_inv_cancel_right]
    rw [hct]; exact Subgroup.mem_center_iff.mp (hcen t) _
  let su : Fˣ := Units.mk0 s hs0
  have hscale : ∀ t, c (s * t) = c t := by
    obtain ⟨g, hg⟩ := x_torus h (fun m => if m = i then su else 1)
    intro t
    have e := conj_eq_of_mem_center (hcen t) g
    simp only [c, map_mul, map_inv, map_commutatorElement, MulAut.conj_apply, hg] at e
    show ⁅x y i j (s * t), x y j l u⁆ * (x y i l (s * t * u))⁻¹ =
      ⁅x y i j t, x y j l u⁆ * (x y i l (t * u))⁻¹
    rw [mul_assoc s t u]
    simpa [su, Ne.symm hij, hij, Ne.symm hil] using e
  have h1 := eq_one_of_scale hadd hs1 hscale t
  rw [hc, h1, one_mul]

theorem lift_neg (α : TypeARoot (r + 1)) (t : F) : y α (-t) = (y α t)⁻¹ := by
  have h0 : y α 0 = 1 := by
    apply mul_left_cancel (a := y α 0)
    rw [h.add, add_zero, mul_one]
  apply eq_inv_of_mul_eq_one_left
  rw [h.add, neg_add_cancel, h0]

/-- **Lifting theorem.** Torus-equivariant additive lifts through a homomorphism with central
kernel satisfy the type A Steinberg relations of `typeASteinbergData r` with `r ≠ 1`, provided
the field has an element other than `0` and `1`. -/
theorem satisfiesSteinbergRelations (hr : r ≠ 1) {s : F} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (typeASteinbergData r).SatisfiesSteinbergRelations y := by
  refine ⟨h.add, ?_⟩
  have hrank : (typeASteinbergData r).rank = .atLeastTwo := ite_eq_right hr
  rw [hrank]
  rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩ hne t u
  change i ≠ j at hij
  change k ≠ l at hkl
  change (⟨(k, l), hkl⟩ : TypeARoot (r + 1)) ≠ TypeARoot.opposite ⟨(i, j), hij⟩ at hne
  unfold SteinbergPresentationData.commutatorProduct typeASteinbergData
  dsimp only
  by_cases hm : j = k
  · subst k
    rw [dite_eq_left rfl]
    have hil : i ≠ l := by
      rintro rfl
      exact hne (Subtype.ext rfl)
    have hc := commutator_lift_consec h hr hij hkl hil hs0 hs1 t u
    rw [x_of_ne hij, x_of_ne hkl, x_of_ne hil] at hc
    simpa [SteinbergCommTerm.parameter] using hc
  · rw [dite_eq_right hm]
    by_cases hn : l = i
    · subst l
      rw [dite_eq_left rfl]
      have hc := commutator_lift_consec h hr hkl hij (Ne.symm hm) hs0 hs1 u t
      rw [x_of_ne hij, x_of_ne hkl, x_of_ne (Ne.symm hm)] at hc
      rw [← commutatorElement_inv, hc, ← lift_neg h]
      simp [SteinbergCommTerm.parameter, mul_comm]
    · rw [dite_eq_right hn]
      have hc := commutator_lift_eq_one h hr hm hn hs0 hs1 t u
      rwa [x_of_ne hij, x_of_ne hkl] at hc

end Langlands.KazhdanPatterson.TypeALifting
