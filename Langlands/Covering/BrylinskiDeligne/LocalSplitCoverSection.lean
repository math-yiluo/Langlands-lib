import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverAlgebra
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootSubgroupInjective
import Langlands.GroupScheme.Reductive.BasedAffineBorel
import Langlands.GroupScheme.SplitExistence.TitsAxioms

/-! # Root combinatorics for the big-cell section of the `n`-fold cover

Preparations for the big-cell section of `LocalSplitCoverSigma`, over any field `k`.

* `prod_ofFn_mul_mem`: in an ordered product of additive one-parameter families, the factors of
  one index `j₀` can be collected on the right modulo a subgroup normalized by that family.
* `rootHeight q`: the pairing with the sum of the positive coroots of the cover, twice the height
  on roots (`rootHeight_root`); it detects positivity (`isPos_iff_rootHeight`).
* `posMinus q i`, `negMinus q i`: the positive roots other than `α_i` and the negative roots other
  than `-α_i`. They are permuted by `s_i` (`reflectionPerm_mem_posMinus`,
  `reflectionPerm_mem_negMinus`) and closed under positive combinations with `±α_i`
  (`negMinus_closed_simple` and its three variants).
* `rootPoint_simple_conj_mem_negMinus` and its three variants show that conjugation by `x_{±i}(s)`
  sends each of the groups `U_{Φ⁺ ∖ {α_i}}(k)` and `U_{Φ⁻ ∖ {-α_i}}(k)` into itself.
* `conj_mem_rootSubgroupPoints`, `rootSubgroupPoints_mono`, `rootPoint_zero`, `rootPoint_neg`.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Topology Filter
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory

namespace Langlands.Covering.BrylinskiDeligne.LocalSplitCover

open SplitK2Cover SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly
open scoped CategoryTheory.MonObj

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

/-! ### Splitting off one root from an ordered product -/

section ListProd

variable {Γ I K : Type*} [Group Γ] [AddCommGroup K] [DecidableEq I]

/-- Let `H` be a subgroup normalized by the elements `x j₀ s`, and let `x` be additive in its
second argument. For an ordered product `∏ᵣ x (f r) (a r)`, assume `x (f r) s ∈ H` for
every position `r` with `f r ≠ j₀` and every `s : K`. Multiplying on the right by
`x j₀ (-σ)`, with `σ` the sum of the coefficients of index `j₀`, gives an element of `H`. -/
theorem prod_ofFn_mul_mem (x : I → K → Γ) (hx : ∀ j s t, x j (s + t) = x j s * x j t)
    (H : Subgroup Γ) (j₀ : I) (hn : ∀ s, ∀ g ∈ H, x j₀ s * g * (x j₀ s)⁻¹ ∈ H) :
    ∀ {m : ℕ} (f : Fin m → I) (a : Fin m → K), (∀ r, f r ≠ j₀ → ∀ s, x (f r) s ∈ H) →
      (List.ofFn fun r => x (f r) (a r)).prod *
        x j₀ (-∑ r, if f r = j₀ then a r else 0) ∈ H := by
  have h0 : ∀ j, x j 0 = 1 := fun j => by
    have e := hx j 0 0
    rw [add_zero] at e
    exact mul_eq_left.mp e.symm
  have hneg : ∀ j s, x j (-s) = (x j s)⁻¹ := fun j s => by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hx, neg_add_cancel, h0]
  intro m
  induction m with
  | zero =>
    intro f a _
    simp [h0]
  | succ m ih =>
    intro f a hf
    have key := ih (fun r => f r.succ) (fun r => a r.succ) (fun r hr => hf r.succ hr)
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    set P := (List.ofFn fun r : Fin m => x (f r.succ) (a r.succ)).prod
    set T := ∑ r : Fin m, if f r.succ = j₀ then a r.succ else 0
    have e : -((if f 0 = j₀ then a 0 else 0) + T) = -T + -(if f 0 = j₀ then a 0 else 0) := by
      abel
    rw [e, hx]
    by_cases h0j : f 0 = j₀
    · rw [ite_eq_left h0j, h0j, hneg j₀ (a 0)]
      have : x j₀ (a 0) * P * (x j₀ (-T) * (x j₀ (a 0))⁻¹) =
          x j₀ (a 0) * (P * x j₀ (-T)) * (x j₀ (a 0))⁻¹ := by group
      rw [this]
      exact hn _ _ key
    · rw [ite_eq_right h0j, neg_zero, h0, mul_one, mul_assoc]
      exact mul_mem (hf 0 h0j _) key

end ListProd

/-! ### Root combinatorics of the cover -/

section Roots

variable {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
  {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h)

/-- The pairing of characters of the torus of the cover with the sum of the positive coroots:
on a root `a` it is twice the height of `a` (`rootHeight_root`). -/
def rootHeight : characterLattice q.pinning.torus →+ ℤ :=
  letI : Fintype q.pinning.rootIndex := Fintype.ofFinite _
  { toFun := fun x => q.pinning.rootDatum.toLinearMap x
      (BasedBorelExponent.positiveCorootSum q.pinning.rootDatum q.pinning.base)
    map_zero' := by simp
    map_add' := fun x y => by simp }

theorem rootHeight_root (a : q.pinning.rootIndex) :
    rootHeight q (q.pinning.rootDatum.root a) = 2 * q.pinning.base.height a := by
  let _ : Fintype q.pinning.rootIndex := Fintype.ofFinite _
  exact BasedBorelExponent.pairing_root_positiveCorootSum q.pinning.rootDatum q.pinning.base a

theorem isPos_iff_rootHeight (a : q.pinning.rootIndex) :
    q.pinning.base.IsPos a ↔ 0 < rootHeight q (q.pinning.rootDatum.root a) := by
  rw [rootHeight_root, q.pinning.base.isPos_iff]
  omega

theorem not_isPos_iff_rootHeight (a : q.pinning.rootIndex) :
    ¬ q.pinning.base.IsPos a ↔ rootHeight q (q.pinning.rootDatum.root a) < 0 := by
  rw [rootHeight_root, q.pinning.base.isPos_iff]
  have := q.pinning.base.height_ne_zero a
  omega

theorem rootHeight_simple (i : q.pinning.base.support) :
    rootHeight q (q.pinning.rootDatum.root i) = 2 := by
  rw [rootHeight_root, RootPairing.Base.height_one_of_mem_support i.2, mul_one]

theorem rootHeight_negIndex (a : q.pinning.rootIndex) :
    rootHeight q (q.pinning.rootDatum.root (negIndex q.pinning.rootDatum a)) =
      -rootHeight q (q.pinning.rootDatum.root a) := by
  rw [HigherRankSteinberg.root_negIndex, map_neg]

theorem two_le_rootHeight {a : q.pinning.rootIndex} (ha : q.pinning.base.IsPos a) :
    2 ≤ rootHeight q (q.pinning.rootDatum.root a) := by
  rw [rootHeight_root]
  rw [q.pinning.base.isPos_iff] at ha
  omega

theorem rootHeight_le_neg_two {a : q.pinning.rootIndex} (ha : ¬ q.pinning.base.IsPos a) :
    rootHeight q (q.pinning.rootDatum.root a) ≤ -2 := by
  have := (not_isPos_iff_rootHeight q a).mp ha
  rw [rootHeight_root] at this ⊢
  omega

/-- The positive roots other than the simple root `i`. -/
abbrev posMinus (i : q.pinning.base.support) : Set q.pinning.rootIndex :=
  ChevalleyData.posMinus (b := q.pinning.base) i

/-- The negative roots other than `-i`, for a simple root `i`. -/
abbrev negMinus (i : q.pinning.base.support) : Set q.pinning.rootIndex :=
  {a | ¬ q.pinning.base.IsPos a ∧ a ≠ negIndex q.pinning.rootDatum i}

theorem mem_posMinus_of_lt {i : q.pinning.base.support} {a : q.pinning.rootIndex}
    (ha : 2 < rootHeight q (q.pinning.rootDatum.root a)) : a ∈ posMinus q i := by
  refine ⟨(isPos_iff_rootHeight q a).mpr (by omega), fun e => ?_⟩
  rw [e, rootHeight_simple] at ha
  omega

theorem mem_negMinus_of_lt {i : q.pinning.base.support} {a : q.pinning.rootIndex}
    (ha : rootHeight q (q.pinning.rootDatum.root a) < -2) : a ∈ negMinus q i := by
  refine ⟨(not_isPos_iff_rootHeight q a).mpr (by omega), fun e => ?_⟩
  rw [e, rootHeight_negIndex, rootHeight_simple] at ha
  omega

/-- The simple reflection `s_i` permutes the positive roots other than `i`. -/
theorem reflectionPerm_mem_posMinus (i : q.pinning.base.support) {a : q.pinning.rootIndex}
    (ha : a ∈ posMinus q i) : q.pinning.rootDatum.reflectionPerm i a ∈ posMinus q i :=
  ChevalleyData.reflectionPerm_mem_posMinus (b := q.pinning.base) i ha

/-- The simple reflection `s_i` permutes the negative roots other than `-i`. -/
theorem reflectionPerm_mem_negMinus (i : q.pinning.base.support) {a : q.pinning.rootIndex}
    (ha : a ∈ negMinus q i) : q.pinning.rootDatum.reflectionPerm i a ∈ negMinus q i := by
  refine ⟨fun hpos => ?_, fun e => ?_⟩
  · by_cases he : q.pinning.rootDatum.reflectionPerm i a = i
    · have e' := congrArg (q.pinning.rootDatum.reflectionPerm i) he
      rw [RootPairing.reflectionPerm_self] at e'
      exact ha.2 e'
    · have := reflectionPerm_mem_posMinus q i ⟨hpos, he⟩
      rw [RootPairing.reflectionPerm_self] at this
      exact ha.1 this.1
  · have e' := congrArg (q.pinning.rootDatum.reflectionPerm i) e
    rw [RootPairing.reflectionPerm_self, negIndex_apply, RootPairing.reflectionPerm_self] at e'
    exact ha.1 (e' ▸ RootPairing.Base.isPos_of_mem_support i.2)

/-- The root of `s_i r`, for a root `r` that is a combination of `i` and `j`. -/
private theorem root_reflectionPerm_of_eq (i : q.pinning.base.support)
    {r j : q.pinning.rootIndex} {a c : ℕ}
    (hr : q.pinning.rootDatum.root r = a • q.pinning.rootDatum.root i +
      c • q.pinning.rootDatum.root j) :
    q.pinning.rootDatum.root (q.pinning.rootDatum.reflectionPerm i r) =
      a • q.pinning.rootDatum.root (negIndex q.pinning.rootDatum i) +
        c • q.pinning.rootDatum.root (q.pinning.rootDatum.reflectionPerm i j) := by
  rw [RootPairing.root_reflectionPerm, hr, map_add, map_nsmul, map_nsmul,
    RootPairing.reflection_apply_self, HigherRankSteinberg.root_negIndex,
    RootPairing.root_reflectionPerm]

/-- **Closure for `x_i`.** A root `a i + c j` with `a, c ≥ 1` and `j` a negative root other than
`-i` is again a negative root other than `-i`. -/
theorem negMinus_closed_simple (i : q.pinning.base.support) {j r : q.pinning.rootIndex}
    (hj : j ∈ negMinus q i) {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hr : q.pinning.rootDatum.root r = a • q.pinning.rootDatum.root i +
      c • q.pinning.rootDatum.root j) : r ∈ negMinus q i := by
  have h1 := root_reflectionPerm_of_eq q i hr
  have hj' := reflectionPerm_mem_negMinus q i hj
  have hb := rootHeight_le_neg_two q hj'.1
  have hs : q.pinning.rootDatum.reflectionPerm i r ∈ negMinus q i := by
    apply mem_negMinus_of_lt
    rw [h1, map_add, map_nsmul, map_nsmul, rootHeight_negIndex, rootHeight_simple, nsmul_eq_mul,
      nsmul_eq_mul]
    have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
    nlinarith
  have := reflectionPerm_mem_negMinus q i hs
  rwa [RootPairing.reflectionPerm_self] at this

/-- **Closure for `x_{-i}`.** A root `a (-i) + c j` with `a, c ≥ 1` and `j` a positive root other
than `i` is again a positive root other than `i`. -/
theorem posMinus_closed_neg_simple (i : q.pinning.base.support) {j r : q.pinning.rootIndex}
    (hj : j ∈ posMinus q i) {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hr : q.pinning.rootDatum.root r =
      a • q.pinning.rootDatum.root (negIndex q.pinning.rootDatum i) +
        c • q.pinning.rootDatum.root j) : r ∈ posMinus q i := by
  have hr' : q.pinning.rootDatum.root r =
      a • (-q.pinning.rootDatum.root i) + c • q.pinning.rootDatum.root j := by
    rw [hr, HigherRankSteinberg.root_negIndex]
  have h1 : q.pinning.rootDatum.root (q.pinning.rootDatum.reflectionPerm i r) =
      a • q.pinning.rootDatum.root i +
        c • q.pinning.rootDatum.root (q.pinning.rootDatum.reflectionPerm i j) := by
    rw [RootPairing.root_reflectionPerm, hr', map_add, map_nsmul, map_nsmul, map_neg,
      RootPairing.reflection_apply_self, neg_neg, RootPairing.root_reflectionPerm]
  have hj' := reflectionPerm_mem_posMinus q i hj
  have hb := two_le_rootHeight q hj'.1
  have hs : q.pinning.rootDatum.reflectionPerm i r ∈ posMinus q i := by
    apply mem_posMinus_of_lt
    rw [h1, map_add, map_nsmul, map_nsmul, rootHeight_simple, nsmul_eq_mul, nsmul_eq_mul]
    have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
    nlinarith
  have := reflectionPerm_mem_posMinus q i hs
  rwa [RootPairing.reflectionPerm_self] at this

/-- **Closure for `x_{-i}` on negative roots.** -/
theorem negMinus_closed_neg_simple (i : q.pinning.base.support) {j r : q.pinning.rootIndex}
    (hj : j ∈ negMinus q i) {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hr : q.pinning.rootDatum.root r =
      a • q.pinning.rootDatum.root (negIndex q.pinning.rootDatum i) +
        c • q.pinning.rootDatum.root j) : r ∈ negMinus q i := by
  have hb := rootHeight_le_neg_two q hj.1
  apply mem_negMinus_of_lt
  rw [hr, map_add, map_nsmul, map_nsmul, rootHeight_negIndex, rootHeight_simple, nsmul_eq_mul,
    nsmul_eq_mul]
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  nlinarith

/-- **Closure for `x_i` on positive roots.** -/
theorem posMinus_closed_simple (i : q.pinning.base.support) {j r : q.pinning.rootIndex}
    (hj : j ∈ posMinus q i) {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hr : q.pinning.rootDatum.root r = a • q.pinning.rootDatum.root i +
      c • q.pinning.rootDatum.root j) : r ∈ posMinus q i := by
  have hb := two_le_rootHeight q hj.1
  apply mem_posMinus_of_lt
  rw [hr, map_add, map_nsmul, map_nsmul, rootHeight_simple, nsmul_eq_mul, nsmul_eq_mul]
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  nlinarith

end Roots

/-! ### Normalizers of root subgroups -/

section Normalizers

variable {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
  {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h)
  {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base} (M : CD.toChevalleyData.ChevGroup k)

/-- If the root generators indexed by `α` normalize `St_T`, conjugation by the corresponding
root point sends `U_T(k)` into itself. -/
theorem rootPoint_conj_mem_of_normalizer {T : Set q.pinning.rootIndex} {α : q.pinning.rootIndex}
    (hα : ∀ s : k, FullSteinbergGroup.rootGenerator (chevalleySteinbergData CD .atLeastTwo) α s ∈
      Subgroup.normalizer (steinbergRootSubgroup k (chevalleySteinbergData CD .atLeastTwo) T :
        Set (FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo))))
    (s : k) {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M T) :
    rootPoint q M α s * g * (rootPoint q M α s)⁻¹ ∈ rootSubgroupPoints q M T := by
  obtain ⟨z, hz, rfl⟩ := hg
  refine ⟨_, (Subgroup.mem_normalizer_iff.mp (hα s) z).mp hz, ?_⟩
  rw [map_mul, map_mul, map_inv]
  rfl

include M in
private theorem rootGenerator_mem_normalizer {S T : Set q.pinning.rootIndex}
    {α : q.pinning.rootIndex} (hαS : α ∈ S)
    (hne : ∀ i ∈ S, ∀ j ∈ T, j ≠ negIndex q.pinning.rootDatum i)
    (hT : ∀ i ∈ S, ∀ j ∈ T, ∀ a c : ℕ, 1 ≤ a → 1 ≤ c → ∀ r,
      q.pinning.rootDatum.root r = a • q.pinning.rootDatum.root i +
        c • q.pinning.rootDatum.root j → r ∈ T) (s : k) :
    FullSteinbergGroup.rootGenerator (chevalleySteinbergData CD .atLeastTwo) α s ∈
      Subgroup.normalizer (steinbergRootSubgroup k (chevalleySteinbergData CD .atLeastTwo) T :
        Set (FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo))) :=
  SteinbergRootGroup.rootsSub_normalizes (fullSteinbergRootGroup CD M) hne hT
    (SteinbergRootGroup.x_mem (fullSteinbergRootGroup CD M) hαS s)

variable {q}

/-- Conjugation by `x_i(s)` sends `U_{Φ⁻ ∖ {-i}}(k)` into itself. -/
theorem rootPoint_simple_conj_mem_negMinus (i : q.pinning.base.support) (s : k)
    {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M (negMinus q i)) :
    rootPoint q M i s * g * (rootPoint q M i s)⁻¹ ∈ rootSubgroupPoints q M (negMinus q i) := by
  refine rootPoint_conj_mem_of_normalizer q M (fun s => ?_) s hg
  refine rootGenerator_mem_normalizer q M (S := {(i : q.pinning.rootIndex)}) rfl ?_ ?_ s
  · rintro _ rfl j hj
    exact hj.2
  · rintro _ rfl j hj a c ha hc r hr
    exact negMinus_closed_simple q i hj ha hc hr

/-- Conjugation by `x_{-i}(s)` sends `U_{Φ⁻ ∖ {-i}}(k)` into itself. -/
theorem rootPoint_negSimple_conj_mem_negMinus (i : q.pinning.base.support) (s : k)
    {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M (negMinus q i)) :
    rootPoint q M (negIndex q.pinning.rootDatum i) s * g *
        (rootPoint q M (negIndex q.pinning.rootDatum i) s)⁻¹ ∈
      rootSubgroupPoints q M (negMinus q i) := by
  refine rootPoint_conj_mem_of_normalizer q M (fun s => ?_) s hg
  refine rootGenerator_mem_normalizer q M
    (S := {negIndex q.pinning.rootDatum (i : q.pinning.rootIndex)}) rfl ?_ ?_ s
  · rintro _ rfl j hj e
    rw [negIndex_negIndex] at e
    exact hj.1 (e ▸ RootPairing.Base.isPos_of_mem_support i.2)
  · rintro _ rfl j hj a c ha hc r hr
    exact negMinus_closed_neg_simple q i hj ha hc hr

/-- Conjugation by `x_{-i}(s)` sends `U_{Φ⁺ ∖ {i}}(k)` into itself. -/
theorem rootPoint_negSimple_conj_mem_posMinus (i : q.pinning.base.support) (s : k)
    {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M (posMinus q i)) :
    rootPoint q M (negIndex q.pinning.rootDatum i) s * g *
        (rootPoint q M (negIndex q.pinning.rootDatum i) s)⁻¹ ∈
      rootSubgroupPoints q M (posMinus q i) := by
  refine rootPoint_conj_mem_of_normalizer q M (fun s => ?_) s hg
  refine rootGenerator_mem_normalizer q M
    (S := {negIndex q.pinning.rootDatum (i : q.pinning.rootIndex)}) rfl ?_ ?_ s
  · rintro _ rfl j hj e
    rw [negIndex_negIndex] at e
    exact hj.2 e
  · rintro _ rfl j hj a c ha hc r hr
    exact posMinus_closed_neg_simple q i hj ha hc hr

/-- Conjugation by `x_i(s)` sends `U_{Φ⁺ ∖ {i}}(k)` into itself. -/
theorem rootPoint_simple_conj_mem_posMinus (i : q.pinning.base.support) (s : k)
    {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M (posMinus q i)) :
    rootPoint q M i s * g * (rootPoint q M i s)⁻¹ ∈ rootSubgroupPoints q M (posMinus q i) := by
  refine rootPoint_conj_mem_of_normalizer q M (fun s => ?_) s hg
  refine rootGenerator_mem_normalizer q M (S := {(i : q.pinning.rootIndex)}) rfl ?_ ?_ s
  · rintro _ rfl j hj e
    have hneg : ¬ q.pinning.base.IsPos (q.pinning.rootDatum.reflectionPerm i i) := by
      have e2 : q.pinning.base.height (q.pinning.rootDatum.reflectionPerm i i) =
          -q.pinning.base.height (i : q.pinning.rootIndex) :=
        q.pinning.base.height_reflectionPerm_self _
      rw [q.pinning.base.isPos_iff, e2, RootPairing.Base.height_one_of_mem_support i.2]
      omega
    rw [negIndex_apply] at e
    exact hneg (e ▸ hj.1)
  · rintro _ rfl j hj a c ha hc r hr
    exact posMinus_closed_simple q i hj ha hc hr

/-- If conjugation by `y` sends the generating root points of `U_Ψ(k)` into `U_Ψ(k)`, then
`y U_Ψ(k) y⁻¹ ⊆ U_Ψ(k)`. -/
theorem conj_mem_rootSubgroupPoints {Ψ : Set q.pinning.rootIndex} {y : rationalPoints G}
    (hy : ∀ α ∈ Ψ, ∀ s : k, y * rootPoint q M α s * y⁻¹ ∈ rootSubgroupPoints q M Ψ)
    {g : rationalPoints G} (hg : g ∈ rootSubgroupPoints q M Ψ) :
    y * g * y⁻¹ ∈ rootSubgroupPoints q M Ψ := by
  have hle : Subgroup.closure {g | ∃ α ∈ Ψ, ∃ t : k, rootPoint q M α t = g} ≤
      (rootSubgroupPoints q M Ψ).comap (MulAut.conj y).toMonoidHom := by
    rw [Subgroup.closure_le]
    rintro _ ⟨α, hα, s, rfl⟩
    exact hy α hα s
  rw [← rootSubgroupPoints_eq_closure] at hle
  exact hle hg

theorem rootSubgroupPoints_mono {Ψ Ψ' : Set q.pinning.rootIndex} (hΨ : Ψ ⊆ Ψ') :
    rootSubgroupPoints q M Ψ ≤ rootSubgroupPoints q M Ψ' := by
  rw [rootSubgroupPoints_eq_closure, rootSubgroupPoints_eq_closure]
  exact Subgroup.closure_mono fun _ ⟨α, hα, t, e⟩ => ⟨α, hΨ hα, t, e⟩

theorem rootPoint_zero (α : q.pinning.rootIndex) : rootPoint q M α (0 : k) = 1 := by
  have e := rootPoint_add q M α (0 : k) 0
  rw [add_zero] at e
  exact mul_eq_left.mp e.symm

theorem rootPoint_neg (α : q.pinning.rootIndex) (s : k) :
    rootPoint q M α (-s) = (rootPoint q M α s)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← rootPoint_add, neg_add_cancel, rootPoint_zero]

end Normalizers

end Langlands.Covering.BrylinskiDeligne.LocalSplitCover
