import Langlands.Covering.BrylinskiDeligne.FullSteinbergLifting
import Langlands.Covering.BrylinskiDeligne.HigherRankSteinbergTypeB2

/-!
# Lifts of root elements of the same root commute

Let `x` be a family of root elements of a group `G` as in `FullSteinbergLifting`: indexed by the
roots of a reduced root datum with integral Chevalley data, satisfying (A), (B), (B′) and (C), on
which the torus words act through the torus scales, and which a matrix representation of `G`
sends to the matrix root elements. Let `q : H → G` be a central extension. This module proves
that any two lifts to `H` of root elements of the same root commute, the hypothesis `hdiag` of
`exists_lift_satisfiesFullSteinbergRelations`. This is step (5) of Steinberg's proof of
Theorem 10 (*Lectures on Chevalley Groups*, Chapter 7, printed pp. 50–51) for `β = α`:

* over a field that is infinite, or finite with more than four elements and not with nine
  elements, the rank-one argument (6c) applies to every root (`commute_of_sq_scaling`);
* over a field with more than four elements in which every simple root has a non-orthogonal
  simple neighbour, the argument (6b) applies: to a simple root `α` with a root `γ` with
  `⟨α, γ^∨⟩ = ±1` by scaling with `h_γ(v)` (`liftsCommute_of_pairing`), and to the long simple
  root of a `B₂` configuration `α = c + 2a` through the commutator of `x_a` and `x_c`
  (`liftsCommute_of_b2`); it then extends to every root by Weyl conjugation
  (`liftsCommute_of_simple`), which needs the conjugation of root elements by the Weyl words of
  simple roots in `G`.

The main result is `liftsCommute`.
-/

noncomputable section

universe u

open scoped commutatorElement

namespace Langlands.Covering.BrylinskiDeligne.HigherRankSteinberg

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory

/-! ### Central commutator pairings -/

section Pairings

variable {k : Type*} [Field k] {G H : Type*} [Group G] [Group H] {q : H →* G}
  (hq : IsCentralExtension q)
include hq

/-- Step (6a) of Steinberg's proof: let `X, Y : k → G` commute elementwise, with `X` additive.
If conjugation by some `g` scales `X` by `λ ≠ 1` and fixes `Y`, then lifts of `X t` and `Y u`
commute. -/
theorem commute_lifts_of_scaling (X Y : k → G) (hX : ∀ t t', X (t + t') = X t * X t')
    (hcomm : ∀ t u, Commute (X t) (Y u)) (g : G) {lam : k} (hlam : lam ≠ 1)
    (hgX : ∀ t, g * X t * g⁻¹ = X (lam * t)) (hgY : ∀ u, g * Y u * g⁻¹ = Y u)
    {t u : k} {e f : H} (he : q e = X t) (hf : q f = Y u) : Commute e f := by
  let s := centralLift hq
  have hs : ∀ z, q (s z) = z := map_centralLift hq
  let Fn : k → H := fun t => ⁅s (X t), s (Y u)⁆
  have hcen : ∀ t, Fn t ∈ Subgroup.center H := fun t => mem_center_of_map_eq_one hq (by
    simp only [Fn, map_commutatorElement, hs]
    exact commutatorElement_eq_one_iff_commute.mpr (hcomm t u))
  have hadd : ∀ t t', Fn (t + t') = Fn t * Fn t' := by
    intro t t'
    change ⁅s (X (t + t')), s (Y u)⁆ = Fn t * Fn t'
    rw [hq.commutatorElement_eq_of_map_eq (a' := s (X t) * s (X t'))
      (by rw [map_mul, hs, hs, hs, hX]) rfl, commutatorElement_mul_left_eq_conj_mul]
    change s (X t) * Fn t' * (s (X t))⁻¹ * Fn t = Fn t * Fn t'
    rw [Subgroup.mem_center_iff.mp (hcen t') (s (X t)), mul_inv_cancel_right,
      Subgroup.mem_center_iff.mp (hcen t) (Fn t')]
  have hscale : ∀ t, Fn (lam * t) = Fn t := by
    intro t
    calc Fn (lam * t) = ⁅s g * s (X t) * (s g)⁻¹, s g * s (Y u) * (s g)⁻¹⁆ :=
          hq.commutatorElement_eq_of_map_eq (by rw [map_mul, map_mul, map_inv, hs, hs, hs, hgX])
            (by rw [map_mul, map_mul, map_inv, hs, hs, hgY])
      _ = s g * Fn t * (s g)⁻¹ := (conjugate_commutatorElement _ _ _).symm
      _ = Fn t := by rw [Subgroup.mem_center_iff.mp (hcen t) (s g), mul_inv_cancel_right]
  have h1 : Fn t = 1 := eq_one_of_add_of_smul_invariant hadd hlam hscale t
  exact commutatorElement_eq_one_iff_commute.mp
    ((hq.commutatorElement_eq_of_map_eq (he.trans (hs _).symm) (hf.trans (hs _).symm)).trans h1)

/-- The first argument of step (6b) of Steinberg's proof: lifts of elements of an additive line
`X` of `G` commute when every unit `b` gives an element `T b` of `G` that scales `X` by `b`,
provided some unit `v` has `v ≠ 1` and `v² − v + 1 ≠ 0`. -/
theorem commute_lifts_of_linear_scaling (X : k → G) (hX : ∀ t t', X (t + t') = X t * X t')
    (T : kˣ → G) (hT : ∀ (b : kˣ) t, T b * X t * (T b)⁻¹ = X ((b : k) * t))
    {v : kˣ} (hv1 : (v : k) ≠ 1) (hv2 : (v : k) ^ 2 - v + 1 ≠ 0)
    {t u : k} {e f : H} (he : q e = X t) (hf : q f = X u) : Commute e f := by
  let s := centralLift hq
  have hs : ∀ z, q (s z) = z := map_centralLift hq
  have hc : ∀ t u, Commute (X t) (X u) := fun t u => by
    change X t * X u = X u * X t
    rw [← hX, ← hX, add_comm]
  let Fn : k → k → H := fun t u => ⁅s (X t), s (X u)⁆
  have hcen : ∀ t u, Fn t u ∈ Subgroup.center H := fun t u => mem_center_of_map_eq_one hq (by
    simp only [Fn, map_commutatorElement, hs]
    exact commutatorElement_eq_one_iff_commute.mpr (hc t u))
  have hleft : ∀ t t' u, Fn (t + t') u = Fn t u * Fn t' u := by
    intro t t' u
    change ⁅s (X (t + t')), s (X u)⁆ = Fn t u * Fn t' u
    rw [hq.commutatorElement_eq_of_map_eq (a' := s (X t) * s (X t'))
      (by rw [map_mul, hs, hs, hs, hX]) rfl, commutatorElement_mul_left_eq_conj_mul]
    change s (X t) * Fn t' u * (s (X t))⁻¹ * Fn t u = Fn t u * Fn t' u
    rw [Subgroup.mem_center_iff.mp (hcen t' u) (s (X t)), mul_inv_cancel_right,
      Subgroup.mem_center_iff.mp (hcen t u) (Fn t' u)]
  have hright : ∀ t u u', Fn t (u + u') = Fn t u * Fn t u' := by
    intro t u u'
    change ⁅s (X t), s (X (u + u'))⁆ = Fn t u * Fn t u'
    rw [hq.commutatorElement_eq_of_map_eq (b' := s (X u) * s (X u')) rfl
      (by rw [map_mul, hs, hs, hs, hX]), commutatorElement_mul_right_eq_mul_conj]
    change Fn t u * s (X u) * Fn t u' * (s (X u))⁻¹ = Fn t u * Fn t u'
    rw [mul_assoc (Fn t u), Subgroup.mem_center_iff.mp (hcen t u') (s (X u)), ← mul_assoc,
      mul_inv_cancel_right]
  have hscale : ∀ (b : kˣ) t u, Fn ((b : k) * t) ((b : k) * u) = Fn t u := by
    intro b t u
    calc Fn ((b : k) * t) ((b : k) * u) =
          ⁅s (T b) * s (X t) * (s (T b))⁻¹, s (T b) * s (X u) * (s (T b))⁻¹⁆ :=
          hq.commutatorElement_eq_of_map_eq (by rw [map_mul, map_mul, map_inv, hs, hs, hs, hT])
            (by rw [map_mul, map_mul, map_inv, hs, hs, hs, hT])
      _ = s (T b) * Fn t u * (s (T b))⁻¹ := (conjugate_commutatorElement _ _ _).symm
      _ = Fn t u := by rw [Subgroup.mem_center_iff.mp (hcen t u) (s (T b)), mul_inv_cancel_right]
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have hw0 : (1 : k) - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
  let w : kˣ := Units.mk0 (1 - (v : k)) hw0
  have hmove : ∀ (c : kˣ) z, Fn ((c : k) * t) z = Fn t ((c : k)⁻¹ * z) := by
    intro c z
    rw [← hscale c t ((c : k)⁻¹ * z), mul_inv_cancel_left₀ c.ne_zero]
  have hμ : ((1 : k) - v)⁻¹ + (v : k)⁻¹ ≠ 1 := by
    intro h
    rw [inv_add_inv hw0 hv0, div_eq_one_iff_eq (mul_ne_zero hw0 hv0)] at h
    apply hv2
    linear_combination h
  have hinv : ∀ z, Fn t ((((1 : k) - v)⁻¹ + (v : k)⁻¹) * z) = Fn t z := by
    intro z
    rw [add_mul, hright, ← hmove v, show ((1 : k) - v)⁻¹ = ((w : kˣ) : k)⁻¹ from rfl, ← hmove w,
      ← hleft, Units.val_mk0, ← add_mul, sub_add_cancel, one_mul]
  have h1 : Fn t u = 1 := eq_one_of_add_of_smul_invariant (hright t) hμ hinv u
  exact commutatorElement_eq_one_iff_commute.mp
    ((hq.commutatorElement_eq_of_map_eq (he.trans (hs _).symm) (hf.trans (hs _).symm)).trans h1)

end Pairings

/-! ### Roots with pairing `±1` or in a `B₂` configuration -/

section RootGeometry

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  [Finite J] [P.IsReduced]

local notation "opp" => negIndex P

/-- A root `α` with a non-orthogonal root `γ ≠ ±α` has a root `δ` with `⟨α, δ^∨⟩ = ±1`, or is the
long root of a `B₂` configuration: `⟨α, a^∨⟩ = 2` and `⟨a, α^∨⟩ = 1` for `a = ±γ`. -/
theorem pairing_one_or_b2 {α γ : J} (hγα : γ ≠ α) (hγo : γ ≠ opp α) (hp : P.pairing α γ ≠ 0) :
    (∃ δ, P.pairing α δ = 1 ∨ P.pairing α δ = -1) ∨
      ∃ a, (a = γ ∨ a = opp γ) ∧ P.pairing α a = 2 ∧ P.pairing a α = 1 := by
  have h := pairing_pair_mem_of_ne (P := P) hγα hγo
  have hs : P.pairing α (P.reflectionPerm γ α) = 2 - P.pairing α γ * P.pairing γ α := by
    rw [RootPairing.pairing_reflectionPerm, pairing_of_root_eq (RootPairing.root_reflectionPerm
      P γ α), RootPairing.reflection_apply_root]
    simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
      RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same, smul_eq_mul]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact (hp h.1).elim
  · exact Or.inl ⟨γ, Or.inl h.1⟩
  · exact Or.inl ⟨γ, Or.inr h.1⟩
  · exact Or.inl ⟨γ, Or.inl h.1⟩
  · exact Or.inr ⟨γ, Or.inl rfl, h.1, h.2⟩
  · exact Or.inl ⟨γ, Or.inr h.1⟩
  · refine Or.inr ⟨opp γ, Or.inr rfl, ?_, ?_⟩
    · rw [pairing_opp_right, h.1]; norm_num
    · rw [pairing_opp_left, h.2]; norm_num
  · exact Or.inl ⟨γ, Or.inl h.1⟩
  · exact Or.inl ⟨P.reflectionPerm γ α, Or.inr (by rw [hs, h.1, h.2]; norm_num)⟩
  · exact Or.inl ⟨γ, Or.inr h.1⟩
  · exact Or.inl ⟨P.reflectionPerm γ α, Or.inr (by rw [hs, h.1, h.2]; norm_num)⟩

omit [Finite J] [P.IsReduced] in
/-- The reflections in opposite roots agree. -/
theorem reflectionPerm_opp_apply (j r : J) :
    P.reflectionPerm (opp j) r = P.reflectionPerm j r := by
  rw [negIndex_apply, reflectionPerm_reflectionPerm', Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, RootPairing.reflectionPerm_self]

end RootGeometry

/-- Any two lifts along `q` of root elements of the root `r` commute. -/
def LiftsCommute {J k G H : Type*} [Group G] [Group H] (q : H →* G) (x : J → k → G) (r : J) :
    Prop :=
  ∀ (t u : k) (e f : H), q e = x r t → q f = x r u → Commute e f

/-! ### The generic base -/

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base} [Finite J] [P.IsReduced] (D : ChevalleyLieData P b) {k : Type u} [Field k]
  {G : Type*} [Group G] {x : J → k → G} {H : Type*} [Group H] {q : H →* G}
  (hq : IsCentralExtension q)

local notation "opp" => negIndex P

local notation "SD" => chevalleySteinbergData D SteinbergRank.atLeastTwo

omit [Finite J] [Field k] in
include hq in
/-- Conjugation transports the commutation of lifts: if some `g` conjugates every root element
of `r'` to a root element of `r`, lifts of root elements of `r'` commute when those of `r` do. -/
theorem LiftsCommute.of_conj {r r' : J} (h : LiftsCommute q x r) (g : G)
    (hg : ∀ t, ∃ t', g * x r' t * g⁻¹ = x r t') : LiftsCommute q x r' := by
  intro t u e f he hf
  obtain ⟨t', ht'⟩ := hg t
  obtain ⟨u', hu'⟩ := hg u
  let g' := centralLift hq g
  have hg' : q g' = g := map_centralLift hq g
  refine (Commute.conj_iff g').mp (h t' u' _ _ ?_ ?_)
  · rw [map_mul, map_mul, map_inv, hg', he, ht']
  · rw [map_mul, map_mul, map_inv, hg', hf, hu']

variable (hT : ∀ (i : J) (a : kˣ) (j : J) (t : k),
  (chevalleySteinbergData D .atLeastTwo).torusWord x i a * x j t *
      ((chevalleySteinbergData D .atLeastTwo).torusWord x i a)⁻¹ =
    x j ((torusScale (P := P) i a j : k) * t))
  (hx : (chevalleySteinbergData D .atLeastTwo).SatisfiesFullSteinbergRelations x)
  (ρ : G →* GL (Fin D.toChevalleyData.n) k)
  (hρ : ∀ j t, ρ (x j t) = D.toChevalleyData.x j
    ((ChevalleyData.signUnit (k := k) (D.toChevalleyData.steinbergSign j) : k) * t))
  (hW : ∀ i ∈ b.support, ∀ j : J, ∃ ε : kˣ, ∀ t : k,
    (chevalleySteinbergData D .atLeastTwo).weylWord x i 1 * x j t *
        ((chevalleySteinbergData D .atLeastTwo).weylWord x i 1)⁻¹ =
      x (P.reflectionPerm i j) ((ε : k) * t))

include hq hx in
/-- Lifts of root elements of `-r` commute when those of `r` do: `w_r(1)` conjugates `x_{-r}`
to `x_r`. -/
theorem LiftsCommute.opp {r : J} (h : LiftsCommute q x r) : LiftsCommute q x (opp r) :=
  h.of_conj hq ((SD).weylWord x r 1) fun t =>
    ⟨_, by rw [← MulAut.conj_apply]; exact (SD).conj_weylWord_opposite_of_rankOne hx.1 r 1 t⟩

include hq hW in
/-- Lifts of root elements of `s_i r` commute when those of `r` do, for a simple root `i`. -/
theorem LiftsCommute.reflect {r i : J} (hi : i ∈ b.support) (h : LiftsCommute q x r) :
    LiftsCommute q x (P.reflectionPerm i r) := by
  obtain ⟨ε, hε⟩ := hW i hi r
  refine h.of_conj hq ((SD).weylWord x i 1)⁻¹ fun t => ⟨(ε : k)⁻¹ * t, ?_⟩
  rw [inv_inv, ← mul_inv_cancel_left₀ ε.ne_zero t, ← hε, mul_inv_cancel_left₀ ε.ne_zero]
  group

include hq hT hx in
/-- Step (6a) of Steinberg's proof for root elements: if the root elements of two roots
`γ ≠ ±δ` commute in `G`, so do their lifts. -/
theorem commute_lifts_of_ne (hsize : Infinite k ∨ 4 < Nat.card k) {γ δ : J} (hδγ : δ ≠ γ)
    (hδo : δ ≠ opp γ) (hcomm : ∀ t u, Commute (x γ t) (x δ u)) {t u : k} {e f : H}
    (he : q e = x γ t) (hf : q f = x δ u) : Commute e f := by
  obtain ⟨a, c, h1, h2⟩ := exists_separating_torus (P := P) hsize hδγ hδo
  refine commute_lifts_of_scaling hq (x γ) (x δ) (fun t t' => (hx.1.1 γ t t').symm) hcomm
    ((SD).torusWord x γ a * (SD).torusWord x δ c)
    (lam := ((torusScale (P := P) γ a γ * torusScale (P := P) δ c γ : kˣ) : k))
    (fun e' => h2 (Units.val_eq_one.mp e')) (fun t => torusPair_conj_of_torusConj D hT γ δ a c γ t)
    (fun u => ?_) he hf
  rw [torusPair_conj_of_torusConj D hT γ δ a c δ u, h1, Units.val_one, one_mul]

include hq hT hx in
/-- Step (6b) of Steinberg's proof for a root `α` with a coroot `γ^∨` such that
`⟨α, γ^∨⟩ = ±1`: scaling by `h_γ(v)` multiplies the root elements of `α` by `v^{±1}`. -/
theorem liftsCommute_of_pairing (hsize : Infinite k ∨ 4 < Nat.card k) {α γ : J}
    (hαγ : P.pairing α γ = 1 ∨ P.pairing α γ = -1) : LiftsCommute q x α := by
  intro t u e f he hf
  obtain ⟨v, hv1, hv2⟩ := exists_unit_ne_one_quadratic hsize
  have hpp : P.pairing α γ * P.pairing α γ = 1 := by rcases hαγ with h | h <;> rw [h] <;> norm_num
  refine commute_lifts_of_linear_scaling hq (x α) (fun t t' => (hx.1.1 α t t').symm)
    (fun c => (SD).torusWord x γ (c ^ P.pairing α γ)) (fun c t => ?_) hv1 hv2 he hf
  rw [hT, torusScale_eq, ← zpow_mul, hpp, zpow_one]

/-! ### The long root of a `B₂` configuration -/

section TypeB2

variable {α a : J}

/-- The long root `c = α - 2a`. -/
local notation "cB" => P.reflectionPerm a α

/-- The short root `a + c = α - a`. -/
local notation "acB" => negIndex P (P.reflectionPerm α a)

include hx in
/-- Root elements of two roots none of whose positive integral combinations is a root commute,
by relation (B). -/
theorem commute_of_no_root_of_satisfies {i j : J} (h : j ≠ opp i)
    (hS : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ r, P.root r ≠ m • P.root i + n • P.root j) (s t : k) :
    Commute (x i s) (x j t) := by
  have hm := commutatorClosed_of_satisfies x D hx.2 Set.univ Set.univ i (Set.mem_univ _) j
    (Set.mem_univ _) h s t
  have h0 : rootSpan x {r | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧
      P.root r = m • P.root i + n • P.root j} = ⊥ :=
    eq_bot_iff.mpr (rootSpan_le x fun r ⟨m, n, hm, hn, hr⟩ _ => (hS m n hm hn r hr).elim)
  rw [h0, Subgroup.mem_bot] at hm
  exact commutatorElement_eq_one_iff_commute.mp hm

include hx in
/-- By relation (B), the commutator of root elements of two nonopposite roots lies in the
subgroup generated by the root elements of any set of roots containing their positive integral
combinations. -/
theorem commutator_mem_rootSpan_of_satisfies {S : Set J} {i j : J} (h : j ≠ opp i)
    (hS : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ r, P.root r = m • P.root i + n • P.root j → r ∈ S)
    (s t : k) : ⁅x i s, x j t⁆ ∈ rootSpan x S :=
  rootSpan_mono x (S := {r | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧
      P.root r = m • P.root i + n • P.root j}) (fun r hr => by
        obtain ⟨m, n, hm, hn, hr⟩ := hr
        exact hS m n hm hn r hr)
    (commutatorClosed_of_satisfies x D hx.2 Set.univ Set.univ i (Set.mem_univ _) j
      (Set.mem_univ _) h s t)

include hx in
/-- Relation (B) for root elements of two nonopposite roots, as a product over the integral
commutator terms. -/
theorem commutator_eq_terms_of_satisfies {i j : J} (h : j ≠ opp i) (s t : k) :
    ⁅x i s, x j t⁆ = ((termList D i j h).map fun q => x q.root (q.parameter s t)).prod := by
  rw [← commutatorProduct_eq_terms D x .atLeastTwo h s t]
  exact hx.2.2 i j h s t

variable (hαa : P.pairing α a = 2) (haα : P.pairing a α = 1)

include hx hαa haα in
/-- The commutator of `x_a` and `x_c` is a root element of `α` times an element of the root
group of `a + c`; the coefficient of `α` does not depend on the parameters. -/
theorem b2_commutator_a_c_of_satisfies :
    ∃ B : k, ∀ s t : k, ∃ g ∈ rootSpan x {acB},
      ⁅x a s, x cB t⁆ = x α (B * (s ^ 2 * t)) * g := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := b2_values hαa haα
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := b2_ne hαa haα
  have hterm : ∀ q : CommutatorTerm P a cB,
      q.j = 1 ∧ (q.i = 1 ∧ q.root = acB ∨ q.i = 2 ∧ q.root = α) := by
    intro q
    obtain ⟨hA, hB⟩ := b2_coords (a := a) (α := α) q.root_eq
    have hb := b2_bounds hαa q.root
    rw [h1, h5] at hA
    rw [h2, h6] at hB
    have hi0 := q.i_pos
    have hj0 := q.j_pos
    have hj : q.j = 1 := by omega
    have hi : q.i = 1 ∨ q.i = 2 := by omega
    refine ⟨hj, ?_⟩
    have hr := q.root_eq
    rw [hj, b2_root_c hαa] at hr
    rcases hi with hi | hi
    · refine Or.inl ⟨hi, P.root.injective ?_⟩
      rw [hr, hi, b2_root_ac haα]
      abel
    · refine Or.inr ⟨hi, P.root.injective ?_⟩
      rw [hr, hi]
      abel
  have hcomm : ∀ s : k, ∀ g ∈ rootSpan x {acB}, Commute (x α s) g := by
    intro s g hg
    have hle : rootSpan x {acB} ≤ Subgroup.centralizer {x α s} := by
      refine rootSpan_le x fun r hr v => ?_
      rw [Set.mem_singleton_iff] at hr
      subst hr
      refine Subgroup.mem_centralizer_singleton_iff.mpr (Eq.symm ?_)
      apply Commute.eq
      apply commute_of_no_root_of_satisfies D hx n10
      intro m n hm hn q hq
      obtain ⟨hA, hB⟩ := b2_coords (a := a) (α := α) hq
      have hb := b2_bounds hαa q
      rw [h3, h7] at hA
      rw [h4, h8] at hB
      omega
    exact (Subgroup.mem_centralizer_singleton_iff.mp (hle hg)).symm
  refine ⟨((termList D a cB n2).map fun q => if q.root = α then (q.coefficient : k) else 0).sum,
    fun s t => ?_⟩
  obtain ⟨g, hg, he⟩ := list_prod_collect x α (rootSpan x {acB})
    (fun s t => (hx.1.1 α s t).symm) hcomm
    (termList D a cB n2) CommutatorTerm.root (fun q => q.parameter s t) (by
      intro q _ hq
      rcases (hterm q).2 with h | h
      · exact y_mem_rootSpan x (Set.mem_singleton_iff.mpr h.2) _
      · exact (hq h.2).elim)
  have hsum : ((termList D a cB n2).map fun q => if q.root = α then q.parameter s t else 0).sum =
      ((termList D a cB n2).map fun q => if q.root = α then (q.coefficient : k) else 0).sum *
        (s ^ 2 * t) := by
    rw [← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro q _
    by_cases hq : q.root = α
    · simp only [hq, ↓reduceIte]
      obtain ⟨hj, hi⟩ := hterm q
      have hi2 : q.i = 2 := by
        rcases hi with h | h
        · exact (n7 (h.2.symm.trans hq)).elim
        · exact h.1
      simp only [CommutatorTerm.parameter, hi2, hj, pow_one]
      ring
    · simp only [hq, ↓reduceIte, zero_mul]
  refine ⟨g, hg, ?_⟩
  rw [commutator_eq_terms_of_satisfies D hx n2 s t, he, hsum]

include hx hαa haα in
/-- The commutator of `x_a` and `x_{a+c}` is a root element of `α`. -/
theorem b2_commutator_a_ac_of_satisfies :
    ∃ C : k, ∀ s t : k, ⁅x a s, x acB t⁆ = x α (C * (s * t)) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := b2_values hαa haα
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := b2_ne hαa haα
  have hterm : ∀ q : CommutatorTerm P a acB, q.i = 1 ∧ q.j = 1 ∧ q.root = α := by
    intro q
    obtain ⟨hA, hB⟩ := b2_coords (a := a) (α := α) q.root_eq
    have hb := b2_bounds hαa q.root
    rw [h1, h7] at hA
    rw [h2, h8] at hB
    have hi0 := q.i_pos
    have hj0 := q.j_pos
    have hi : q.i = 1 := by omega
    have hj : q.j = 1 := by omega
    refine ⟨hi, hj, P.root.injective ?_⟩
    rw [q.root_eq, hi, hj, b2_root_ac haα]
    abel
  refine ⟨((termList D a acB n1).map fun q => (q.coefficient : k)).sum, fun s t => ?_⟩
  obtain ⟨g, hg, he⟩ := list_prod_collect x α ⊥ (fun s t => (hx.1.1 α s t).symm)
    (fun s g hg => by rw [Subgroup.mem_bot.mp hg]; exact Commute.one_right _)
    (termList D a acB n1) CommutatorTerm.root (fun q => q.parameter s t)
    (fun q _ hq => (hq (hterm q).2.2).elim)
  have hsum : ((termList D a acB n1).map fun q => if q.root = α then q.parameter s t else 0).sum =
      ((termList D a acB n1).map fun q => (q.coefficient : k)).sum * (s * t) := by
    rw [← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro q _
    obtain ⟨hi, hj, hr⟩ := hterm q
    simp only [hr, ↓reduceIte, CommutatorTerm.parameter, hi, hj, pow_one]
    ring
  rw [commutator_eq_terms_of_satisfies D hx n1 s t, he, hsum, Subgroup.mem_bot.mp hg, mul_one]

include hx hαa haα in
/-- The commutator of `x_{-a}` and `x_{a+c}` lies in the root group of `c`. -/
theorem b2_commutator_opp_a_ac_of_satisfies (s t : k) :
    ⁅x (opp a) s, x acB t⁆ ∈ rootSpan x {cB} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := b2_values hαa haα
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := b2_ne hαa haα
  have hne : acB ≠ opp (opp a) := by rw [negIndex_negIndex]; exact n3
  apply commutator_mem_rootSpan_of_satisfies D hx hne
  intro i j hi hj r hr
  obtain ⟨hA, hB⟩ := b2_coords (a := a) (α := α) hr
  have hb := b2_bounds hαa r
  rw [h9, h7] at hA
  rw [h10, h8] at hB
  have hi1 : i = 1 := by omega
  have hj1 : j = 1 := by omega
  rw [Set.mem_singleton_iff]
  apply P.root.injective
  rw [hr, hi1, hj1, root_negIndex, b2_root_ac haα, b2_root_c hαa]
  abel

include hx hαa haα in
/-- The root elements of `-a` and `c` commute. -/
theorem b2_commute_opp_a_c_of_satisfies (s t : k) : Commute (x (opp a) s) (x cB t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := b2_values hαa haα
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := b2_ne hαa haα
  have hne : cB ≠ opp (opp a) := by rw [negIndex_negIndex]; exact n4
  apply commute_of_no_root_of_satisfies D hx hne
  intro m n hm hn r hr
  obtain ⟨hA, hB⟩ := b2_coords (a := a) (α := α) hr
  have hb := b2_bounds hαa r
  rw [h9, h5] at hA
  omega

include hx hαa haα in
/-- The root elements of `α` commute with those of `a`, `c` and `a + c`. -/
theorem b2_commute_alpha_of_satisfies {r : J} (hr : r = a ∨ r = cB ∨ r = acB) (u v : k) :
    Commute (x α u) (x r v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := b2_values hαa haα
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := b2_ne hαa haα
  have hne : r ≠ opp α := by
    rcases hr with h | h | h <;> rw [h] <;> assumption
  apply commute_of_no_root_of_satisfies D hx hne
  intro m n hm hn q hq
  obtain ⟨hA, hB⟩ := b2_coords (a := a) (α := α) hq
  have hb := b2_bounds hαa q
  rw [h3] at hA
  rw [h4] at hB
  rcases hr with h | h | h <;> rw [h] at hA hB
  · rw [h1] at hA; rw [h2] at hB; omega
  · rw [h5] at hA; rw [h6] at hB; omega
  · rw [h7] at hA; rw [h8] at hB; omega

include hαa haα hx ρ hρ in
/-- If the coefficients of `α` in the commutators of `x_a` with `x_c` and with `x_{a+c}` both
vanish, no element of `G` that normalizes the subgroup generated by the root elements of `c` and
`a + c` conjugates `x_c(1)` to a nontrivial root element of `α` (Steinberg, Lemma 36, through the
matrix representation). -/
private theorem b2_not_mem {ε : k} (hε : ε ≠ 0) : x α ε ∉ rootSpan x {j | j ∈ [cB, acB]} := by
  classical
  intro hmem
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := b2_values hαa haα
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := b2_ne hαa haα
  obtain ⟨θ, hθ⟩ : ∃ θ : X →+ ℤ, ∀ r, θ (P.root r) = 3 * P.pairing r α - P.pairing r a :=
    ⟨b2Height α a, b2Height_root⟩
  have hmemS : ∀ {i : J}, i ∈ ({j | j ∈ [cB, acB]} : Set J) → i = cB ∨ i = acB := by
    intro i hi
    simpa using hi
  have hθc : θ (P.root cB) = 2 := by rw [hθ, h5, h6]; norm_num
  have hθac : θ (P.root acB) = 3 := by rw [hθ, h7, h8]; norm_num
  have hθα : θ (P.root α) = 4 := by rw [hθ, h3, h4]; norm_num
  have hclosed : IsClosedPositive P θ {j | j ∈ [cB, acB]} := by
    refine ⟨fun j hj => ?_, fun i hi j hj r m n hm hn hr => ?_⟩
    · rcases hmemS hj with rfl | rfl <;> omega
    · exfalso
      obtain ⟨hA', hB'⟩ := b2_coords (a := a) (α := α) hr
      have hb := b2_bounds hαa r
      rcases hmemS hi with rfl | rfl <;> rcases hmemS hj with rfl | rfl <;>
        simp only [h5, h6, h7, h8] at hA' hB' <;> omega
  have hnd2 : [cB, acB].Nodup :=
    List.nodup_cons.mpr ⟨fun h => n11 (List.mem_singleton.mp h), List.nodup_singleton _⟩
  have hs2 : [cB, acB].Pairwise fun i j => θ (P.root i) ≤ θ (P.root j) :=
    List.pairwise_pair.mpr (by omega)
  obtain ⟨cc, hcc⟩ := exists_ordered_rootProduct x [cB, acB] hnd2 hs2 hclosed
    (fun j _ s t => (hx.1.1 j s t).symm) (commutatorClosed_of_satisfies x D hx.2 _ _) hmem
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hcc
  have hnd3 : [cB, acB, α].Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr
      ⟨fun h => n7 (List.mem_singleton.mp h), List.nodup_singleton _⟩⟩
    rcases List.mem_cons.mp h with h | h
    · exact n11 h
    · exact n6 (List.mem_singleton.mp h)
  have hs3 : [cB, acB, α].Pairwise fun i j => θ (P.root i) ≤ θ (P.root j) := by
    refine List.pairwise_cons.mpr ⟨fun j hj => ?_, List.pairwise_cons.mpr
      ⟨fun j hj => ?_, List.pairwise_singleton _ _⟩⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · rw [List.mem_singleton.mp hj]; omega
    · rw [List.mem_singleton.mp hj]; omega
  have hpos3 : ∀ j ∈ [cB, acB, α], 0 < θ (P.root j) := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> omega
  have hneg : x α (-ε) = (x α ε)⁻¹ := (SD).family_neg hx.1 α ε
  have hprod : ([cB, acB, α].map fun j => x j (Function.update cc α (-ε) j)).prod = 1 := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Function.update_self, Function.update_of_ne n6, Function.update_of_ne n7]
    rw [← mul_assoc, ← hcc, hneg, mul_inv_cancel]
  have h0 := coeff_eq_zero_of_diagonal x D ρ [cB, acB, α] hnd3 hs3 hpos3
    (fun j _ t => hρ j t) (Function.update cc α (-ε)) (by
      intro i j hij
      rw [hprod, map_one, Units.val_one]
      exact Matrix.one_apply_ne hij) α (by simp)
  rw [Function.update_self, neg_eq_zero] at h0
  exact hε h0

include hαa haα hx ρ hρ in
/-- In `G`, the root elements of the long root `α` of a `B₂` configuration lie in the subgroup
generated by the root elements of `a`, `c` and `a + c`, provided the Weyl word of `±a`
conjugates `x_c` to `x_α`. -/
theorem b2_mem_rootSpan {j : J} (hj : j = a ∨ j = opp a)
    (hWj : ∃ ε : kˣ, ∀ t : k, (SD).weylWord x j 1 * x cB t * ((SD).weylWord x j 1)⁻¹ =
      x α ((ε : k) * t)) (t : k) :
    x α t ∈ rootSpan x {a, cB, acB} := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := b2_ne hαa haα
  obtain ⟨B, hBG⟩ := b2_commutator_a_c_of_satisfies D hx hαa haα
  obtain ⟨C, hCG⟩ := b2_commutator_a_ac_of_satisfies D hx hαa haα
  have hcomm_mem : ∀ {K : Subgroup G} {g z : G}, g ∈ K → z ∈ K → ⁅g, z⁆ ∈ K := by
    intro K g z hg hz
    rw [commutatorElement_def]
    exact K.mul_mem (K.mul_mem (K.mul_mem hg hz) (K.inv_mem hg)) (K.inv_mem hz)
  have haH : ∀ s : k, x a s ∈ rootSpan x {a, cB, acB} := fun s => y_mem_rootSpan x (by simp) s
  have hcH : ∀ s : k, x cB s ∈ rootSpan x {a, cB, acB} := fun s => y_mem_rootSpan x (by simp) s
  have hacH : ∀ s : k, x acB s ∈ rootSpan x {a, cB, acB} :=
    fun s => y_mem_rootSpan x (by simp) s
  by_cases hB0 : B = 0
  · by_cases hC0 : C = 0
    · exfalso
      -- `x_{±a}` normalize the subgroup `U` generated by the root elements of `c` and `a + c`
      let U := rootSpan x {j | j ∈ [cB, acB]}
      have hcU : ∀ s, x cB s ∈ U := fun s => y_mem_rootSpan x (by simp) s
      have hacU : ∀ s, x acB s ∈ U := fun s => y_mem_rootSpan x (by simp) s
      have hconj : ∀ g z : G, g * z * g⁻¹ = ⁅g, z⁆ * z := fun g z => by
        rw [commutatorElement_def]
        group
      have hnorm : ∀ r, (r = a ∨ r = opp a) → ∀ s : k,
          U ≤ U.comap (MulAut.conj (x r s)).toMonoidHom := by
        intro r hr s
        refine rootSpan_le x (fun i hi t => ?_)
        rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hconj]
        have hi' : i = cB ∨ i = acB := by simpa using hi
        rcases hr with rfl | rfl <;> rcases hi' with rfl | rfl
        · obtain ⟨g, hg, e⟩ := hBG s t
          rw [e, hB0, zero_mul, (SD).family_zero hx.1, one_mul]
          exact U.mul_mem (rootSpan_mono x (by simp) hg) (hcU t)
        · rw [hCG s t, hC0, zero_mul, (SD).family_zero hx.1, one_mul]
          exact hacU t
        · rw [commutatorElement_eq_one_iff_commute.mpr
            (b2_commute_opp_a_c_of_satisfies D hx hαa haα s t), one_mul]
          exact hcU t
        · exact U.mul_mem (rootSpan_mono x (by simp)
            (b2_commutator_opp_a_ac_of_satisfies D hx hαa haα s t)) (hacU t)
      have hnorm' : ∀ s : k, (U ≤ U.comap (MulAut.conj (x j s)).toMonoidHom) ∧
          U ≤ U.comap (MulAut.conj (x (opp j) s)).toMonoidHom := by
        intro s
        rcases hj with rfl | rfl
        · exact ⟨hnorm _ (Or.inl rfl) s, hnorm _ (Or.inr rfl) s⟩
        · rw [negIndex_negIndex]
          exact ⟨hnorm _ (Or.inr rfl) s, hnorm _ (Or.inl rfl) s⟩
      obtain ⟨ε, hε⟩ := hWj
      have hmemα : x α (ε : k) ∈ U := by
        rw [← mul_one (ε : k), ← hε 1]
        rw [SteinbergPresentationData.weylWord, show ∀ g₁ g₂ g₃ z : G,
            g₁ * g₂ * g₃ * z * (g₁ * g₂ * g₃)⁻¹ =
              MulAut.conj g₁ (MulAut.conj g₂ (MulAut.conj g₃ z)) by
          intro g₁ g₂ g₃ z; simp only [MulAut.conj_apply]; group]
        exact (hnorm' _).1 ((hnorm' _).2 ((hnorm' _).1 (hcU 1)))
      exact b2_not_mem D hx ρ hρ hαa haα ε.ne_zero hmemα
    · have e := hCG 1 (t / C)
      rw [one_mul, mul_div_cancel₀ _ hC0] at e
      rw [← e]
      exact hcomm_mem (haH 1) (hacH _)
  · obtain ⟨g, hg, e⟩ := hBG 1 (t / B)
    rw [one_pow, one_mul, mul_div_cancel₀ _ hB0] at e
    have hx' : x α t = ⁅x a (1 : k), x cB (t / B)⁆ * g⁻¹ := by
      rw [e]
      group
    rw [hx']
    refine Subgroup.mul_mem _ (hcomm_mem (haH 1) (hcH _)) (Subgroup.inv_mem _ ?_)
    exact rootSpan_mono x (Set.singleton_subset_iff.mpr (by simp)) hg

include hq hαa haα hT hx ρ hρ in
/-- Step (6b) of Steinberg's proof for the long root `α = c + 2a` of a `B₂` configuration: the
lifts of the root elements of `α` commute with those of `a`, `c` and `a + c` by (6a), hence with
those of the subgroup they generate, which contains the root elements of `α`. -/
theorem liftsCommute_of_b2 (hsize : Infinite k ∨ 4 < Nat.card k) {j : J} (hj : j = a ∨ j = opp a)
    (hWj : ∃ ε : kˣ, ∀ t : k, (SD).weylWord x j 1 * x cB t * ((SD).weylWord x j 1)⁻¹ =
      x α ((ε : k) * t)) : LiftsCommute q x α := by
  intro t u e f he hf
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := b2_ne hαa haα
  have hcommG : ∀ r, (r = a ∨ r = cB ∨ r = acB) → ∀ s v : k, Commute (x α s) (x r v) :=
    fun r hr s v => b2_commute_alpha_of_satisfies D hx hαa haα hr s v
  have hle : rootSpan x {a, cB, acB} ≤ (Subgroup.centralizer {e}).map q := by
    refine rootSpan_le x (fun r hr v => ?_)
    have hr' : r = a ∨ r = cB ∨ r = acB := by simpa using hr
    have hne : r ≠ α ∧ r ≠ opp α := by
      rcases hr' with rfl | rfl | rfl
      exacts [⟨n5, n8⟩, ⟨n6, n9⟩, ⟨n7, n10⟩]
    refine Subgroup.mem_map.mpr ⟨centralLift hq (x r v), ?_, map_centralLift hq _⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (commute_lifts_of_ne D hq hT hx hsize hne.1 hne.2 (hcommG r hr' ·) he
      (map_centralLift hq _)).eq.symm
  obtain ⟨f', hf', hqf'⟩ := Subgroup.mem_map.mp
    (hle (b2_mem_rootSpan D hx ρ hρ hαa haα hj hWj u))
  have hz : f'⁻¹ * f ∈ Subgroup.center H :=
    mem_center_of_map_eq_one hq (by rw [map_mul, map_inv, hqf', hf, inv_mul_cancel])
  rw [← mul_inv_cancel_left f' f]
  exact Commute.mul_right (Subgroup.mem_centralizer_singleton_iff.mp hf').symm
    (Subgroup.mem_center_iff.mp hz e)

end TypeB2

/-! ### Simple roots and the main theorem -/

include hq hT hx ρ hρ hW in
/-- Step (6b) of Steinberg's proof for a simple root `i` with a simple root `j ≠ i` such that
`⟨i, j^∨⟩ ≠ 0`: either some root `δ` has `⟨i, δ^∨⟩ = ±1`, or `i` is the long root of a `B₂`
configuration with short root `±j`, and the Weyl word of `j` conjugates the root elements of
`s_j(i)` to those of `i`. -/
theorem liftsCommute_of_simple (hsize : Infinite k ∨ 4 < Nat.card k) {i j : J}
    (hi : i ∈ b.support) (hj : j ∈ b.support) (hji : j ≠ i) (hp : P.pairing i j ≠ 0) :
    LiftsCommute q x i := by
  have hjo : j ≠ opp i := simple_ne_opp_simple' ⟨j, hj⟩ ⟨i, hi⟩
  rcases pairing_one_or_b2 hji hjo hp with ⟨δ, hδ⟩ | ⟨a, ha, hαa, haα⟩
  · exact liftsCommute_of_pairing D hq hT hx hsize hδ
  · have hja : j = a ∨ j = opp a := by
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (negIndex_negIndex P j).symm
    refine liftsCommute_of_b2 D hq hT hx ρ hρ hαa haα hsize hja ?_
    obtain ⟨ε, hε⟩ := hW j hj (P.reflectionPerm a i)
    refine ⟨ε, fun t => ?_⟩
    rw [hε]
    congr 1
    rcases ha with rfl | rfl
    · exact RootPairing.reflectionPerm_self _ _ _
    · rw [reflectionPerm_opp_apply, RootPairing.reflectionPerm_self]

include hq hT hx ρ hρ hW in
/-- Any two lifts to `H` of root elements of the same root commute, over a field that is
infinite, or finite with more than four elements and, when some simple root is orthogonal to all
other simple roots, not with nine elements. -/
theorem liftsCommute (hfield : Infinite k ∨ (4 < Nat.card k ∧ (Nat.card k ≠ 9 ∨
      ∀ a ∈ b.support, ∃ c ∈ b.support, c ≠ a ∧ P.pairing a c ≠ 0))) (r : J) :
    LiftsCommute q x r := by
  by_cases h9 : Infinite k ∨ (4 < Nat.card k ∧ Nat.card k ≠ 9)
  · intro t u e f he hf
    refine commute_of_sq_scaling hq (x r) (hx.1.1 r) ((SD).torusWord x r) (fun c t => ?_)
      (exists_sq_parameters h9) he hf
    rw [← MulAut.conj_apply]
    exact (SD).conj_torusWord_of_rankOne hx.1 r c t
  · have hsize : Infinite k ∨ 4 < Nat.card k := by
      rcases hfield with h | h
      · exact Or.inl h
      · exact Or.inr h.1
    have hnb : ∀ a ∈ b.support, ∃ c ∈ b.support, c ≠ a ∧ P.pairing a c ≠ 0 := by
      rcases hfield with h | ⟨h4, h | h⟩
      · exact absurd (Or.inl h) h9
      · exact absurd (Or.inr ⟨h4, h⟩) h9
      · exact h
    refine b.induction_reflect r (p := LiftsCommute q x) (fun i hi => hi.opp D hq hx)
      (fun i hi => ?_) (fun i j hi hj => hi.reflect D hq hW hj)
    obtain ⟨c, hc, hci, hp⟩ := hnb i hi
    exact liftsCommute_of_simple D hq hT hx ρ hρ hW hsize hi hc hci hp

end Langlands.Covering.BrylinskiDeligne.HigherRankSteinberg
