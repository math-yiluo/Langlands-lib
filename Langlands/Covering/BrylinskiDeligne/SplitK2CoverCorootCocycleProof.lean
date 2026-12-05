import Langlands.Covering.BrylinskiDeligne.SplitK2CoverWeylLifts

/-! # Steinberg's cocycle formula for every root of the `K₂` cover

For a cover `S : SteinbergTorusCover q M δ E` of a split reductive group `G(k)` by `K₂(k)`, the
coroot sections satisfy `s_α(a) s_α(b) = s_α(ab) {a, b}^{Q(α^∨)}` for every root `α` of the
simply connected derived cover `C`, not only for the simple roots. The final theorem
`corootSectionCocycleStatement_holds` proves `CorootSectionCocycleStatement`.

* Over a finite field `K₂(k)` is trivial and the defect `s_α(a) s_α(b) s_α(ab)⁻¹`, which lies over
  `1` in `G(k)`, is `1`.
* Over an infinite field a positive root `j` is the image `w i` of a simple root `i` under the Weyl
  group, and some `n ∈ E` conjugates `x̃_{±i}` to `x̃_{±j}` up to the central kernel. That
  error is an additive central function of the parameter, invariant under multiplication by `u²`
  because `s_i(u) x̃_i(t) s_i(u)⁻¹ = x̃_i(u² t)`; choosing `u² ≠ 1` it vanishes. So `n` conjugates
  `s_i` to `s_j`, and the formula at `j` follows from `corootSection_mul_simple`, with
  `Q(α_j^∨) = Q(α_i^∨)` by Weyl invariance.
* For a negative root, `s_{−β}(a) = s_β(−a⁻¹) s_β(−1)⁻¹` and the bimultiplicativity of the symbol
  carry the formula over from the positive root `β`.

Sources: Brylinski–Deligne, *Central extensions of reductive groups by K₂*, Publ. Math. IHÉS 94
(2001), (11.1.4)–(11.1.5), printed p. 73; Gan–Gao, *The Langlands–Weissman program for
Brylinski–Deligne extensions*, Astérisque 398 (2018), §2.4, printed pp. 197–198; Steinberg,
*Lectures on Chevalley Groups* (2016), Chapter 3, Lemmas 19–20, printed pp. 22–23.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitCoverSteinbergRootData SplitReductiveCoverAssembly

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

/-! ### Elementary lemmas -/

/-- An additive map from a field to a group that is invariant under multiplication by some
`c ≠ 1` is trivial. -/
theorem eq_one_of_add_of_mul_invariant {k : Type*} [Field k] {E : Type*} [Group E]
    (ζ : k → E) (hadd : ∀ s t, ζ (s + t) = ζ s * ζ t) (c : k) (hc : c ≠ 1)
    (hinv : ∀ t, ζ (c * t) = ζ t) (t : k) : ζ t = 1 := by
  have hc' : c - 1 ≠ 0 := sub_ne_zero.2 hc
  have h := hinv (t / (c - 1))
  have hct : c * (t / (c - 1)) = t / (c - 1) + t := by
    field_simp
    ring
  rw [hct, hadd] at h
  exact mul_eq_left.1 h

theorem milnorK2Symbol_one_left {k : Type*} [Field k] (b : kˣ) :
    MilnorK2.symbol k 1 b = 1 := by
  have h := (MilnorK2.symbol k).map_mul_left 1 1 b
  rw [one_mul] at h
  exact left_eq_mul.1 h

theorem milnorK2Symbol_inv_left {k : Type*} [Field k] (a b : kˣ) :
    MilnorK2.symbol k a⁻¹ b = (MilnorK2.symbol k a b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← (MilnorK2.symbol k).map_mul_left, inv_mul_cancel, milnorK2Symbol_one_left]

theorem milnorK2Symbol_one_right {k : Type*} [Field k] (a : kˣ) :
    MilnorK2.symbol k a 1 = 1 := by
  have h := (MilnorK2.symbol k).map_mul_right a 1 1
  rw [one_mul] at h
  exact left_eq_mul.1 h

theorem milnorK2Symbol_inv_right {k : Type*} [Field k] (a b : kˣ) :
    MilnorK2.symbol k a b⁻¹ = (MilnorK2.symbol k a b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← (MilnorK2.symbol k).map_mul_right, inv_mul_cancel, milnorK2Symbol_one_right]

/-- Conjugation by `c s` with `c` central agrees with conjugation by `s`, and a central factor
`z` passes through. -/
theorem conj_central_mul {E : Type*} [Group E] {c z : E} (hc : c ∈ Subgroup.center E)
    (hz : z ∈ Subgroup.center E) (s x : E) :
    c * s * (z * x) * (c * s)⁻¹ = z * (s * x * s⁻¹) := by
  have h1 : ∀ g, g * c = c * g := Subgroup.mem_center_iff.1 hc
  have h2 : ∀ g, g * z = z * g := Subgroup.mem_center_iff.1 hz
  calc c * s * (z * x) * (c * s)⁻¹ = c * (s * z * x * s⁻¹) * c⁻¹ := by group
    _ = c * (z * (s * x * s⁻¹)) * c⁻¹ := by rw [h2 s]; group
    _ = z * (s * x * s⁻¹) := by rw [← h1]; group

namespace SteinbergTorusCover

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type*} [Group E] (S : SteinbergTorusCover q M δ E)

/-! ### The defect lies in the image of `K₂` -/

theorem mem_center_of_rightHom_eq_one {x : E} (hx : S.extension.rightHom x = 1) :
    x ∈ Subgroup.center E :=
  S.central (by rw [S.extension.range_inl_eq_ker_rightHom]; exact hx)

theorem inl_mem_center (x : MilnorK2 k) : S.extension.inl x ∈ Subgroup.center E :=
  S.central ⟨x, rfl⟩

theorem steinbergHom_torusDefect (α : q.pinning.rootIndex) (a b : kˣ) :
    S.steinbergHom (FullSteinbergGroup.torusDefect _ α a b) =
      S.corootSection α a * S.corootSection α b * (S.corootSection α (a * b))⁻¹ := by
  simp only [FullSteinbergGroup.torusDefect, SteinbergPresentationData.torusDefectWord, map_mul,
    map_inv]
  rfl

/-- The defect `s_α(a) s_α(b) s_α(ab)⁻¹` lies over `1`. -/
theorem rightHom_corootDefect (α : q.pinning.rootIndex) (a b : kˣ) :
    S.extension.rightHom
      (S.corootSection α a * S.corootSection α b * (S.corootSection α (a * b))⁻¹) = 1 := by
  rw [← steinbergHom_torusDefect, S.rightHom_steinbergHom,
    pinnedFullSteinbergProjection_torusDefect]
  exact map_one _

/-- Over a finite field the cocycle formula holds because `K₂(k)` is trivial. -/
theorem corootSection_mul_of_finite [Finite k] (α : q.pinning.rootIndex) (a b : kˣ) :
    S.corootSection α a * S.corootSection α b =
      S.corootSection α (a * b) *
        S.extension.inl (MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv α))) := by
  obtain ⟨y, hy⟩ : S.corootSection α a * S.corootSection α b * (S.corootSection α (a * b))⁻¹ ∈
      S.extension.inl.range := by
    rw [S.extension.range_inl_eq_ker_rightHom]
    exact S.rightHom_corootDefect α a b
  rw [MilnorK2.eq_one_of_finite y, map_one] at hy
  rw [MilnorK2.eq_one_of_finite (MilnorK2.symbol k a b ^ _), map_one, mul_one]
  exact mul_inv_eq_one.1 hy.symm

/-! ### Rank-one identities -/

/-- `ñ_{−α}(−a⁻¹) = ñ_α(a)`. -/
theorem weylLift_opposite (α : q.pinning.rootIndex) (a : kˣ) :
    S.weylLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) (-a⁻¹) = S.weylLift α a := by
  rw [S.weylLift_eq ((chevalleySteinbergData CD .atLeastTwo).opposite α), (chevalleySteinbergData CD .atLeastTwo).opposite_involutive α,
    S.weylLift_eq_opposite α a]
  simp only [Units.val_neg, Units.val_inv_eq_inv_val, inv_neg, inv_inv, neg_neg]

/-- Conjugation by `s_α(u)` multiplies the parameter of `x̃_α` by `u²`. -/
theorem conj_corootSection_rootLift (α : q.pinning.rootIndex) (u : kˣ) (t : k) :
    S.corootSection α u * S.rootLift α t * (S.corootSection α u)⁻¹ =
      S.rootLift α ((u : k) ^ 2 * t) := by
  have h1 := S.conj_weylLift_rootLift α (-1) t
  have h2 := S.conj_weylLift_rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) (-u⁻¹)
    (-(((-1 : kˣ) : k) ^ (-2 : ℤ)) * t)
  rw [S.weylLift_opposite α u, (chevalleySteinbergData CD .atLeastTwo).opposite_involutive α]
    at h2
  have hu : (u : k) ≠ 0 := u.ne_zero
  calc S.corootSection α u * S.rootLift α t * (S.corootSection α u)⁻¹
      = S.weylLift α u * (S.weylLift α (-1) * S.rootLift α t * (S.weylLift α (-1))⁻¹) *
          (S.weylLift α u)⁻¹ := by
        rw [corootSection_eq]
        group
    _ = _ := by
        rw [h1, h2]
        congr 1
        simp only [Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val, zpow_neg, zpow_two]
        field_simp

/-- `s_{−β}(a) = s_β(−a⁻¹) s_β(−1)⁻¹`. -/
theorem corootSection_opposite (β : q.pinning.rootIndex) (a : kˣ) :
    S.corootSection ((chevalleySteinbergData CD .atLeastTwo).opposite β) a = S.corootSection β (-a⁻¹) * (S.corootSection β (-1))⁻¹ := by
  have h1 := S.weylLift_opposite ((chevalleySteinbergData CD .atLeastTwo).opposite β) a
  have h2 := S.weylLift_opposite ((chevalleySteinbergData CD .atLeastTwo).opposite β) (-1)
  rw [(chevalleySteinbergData CD .atLeastTwo).opposite_involutive β] at h1 h2
  rw [corootSection_eq, ← h1, ← h2, corootSection_eq, corootSection_eq, inv_neg, inv_one, neg_neg,
    S.weylLift_neg β 1]
  group

/-! ### Transport by conjugation -/

/-- If conjugation by `n` carries `x̃_i` to `x̃_j` and `x̃_{−i}` to `x̃_{−j}` up to the kernel of
the projection to `G(k)`, it carries `s_i(a)` to `s_j(a)` up to that kernel. -/
theorem rightHom_conj_corootSection (n : E) (i j : q.pinning.rootIndex)
    (hx : ∀ t, S.extension.rightHom (MulAut.conj n (S.rootLift i t)) =
      S.extension.rightHom (S.rootLift j t))
    (hy : ∀ t, S.extension.rightHom
        (MulAut.conj n (S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite i) t)) =
      S.extension.rightHom (S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite j) t))
    (a : kˣ) :
    S.extension.rightHom (MulAut.conj n (S.corootSection i a)) =
      S.extension.rightHom (S.corootSection j a) := by
  simp only [corootSection_eq, weylLift_eq, map_mul, hx, hy]

/-- **Rigidity of the root lifts.** If conjugation by `n` carries `x̃_i` to `x̃_j` and `x̃_{−i}` to
`x̃_{−j}` up to the kernel of the projection, and some unit has square different from `1`, then
conjugation by `n` carries `x̃_i(t)` to `x̃_j(t)` exactly. The error `ζ(t)` is a central additive
function of `t`, and conjugating `s_i(u) x̃_i(t) s_i(u)⁻¹ = x̃_i(u² t)` by `n` shows
`ζ(u² t) = ζ(t)`. -/
theorem conj_rootLift_eq (n : E) (i j : q.pinning.rootIndex) (u : kˣ) (hu : (u : k) ^ 2 ≠ 1)
    (hx : ∀ t, S.extension.rightHom (MulAut.conj n (S.rootLift i t)) =
      S.extension.rightHom (S.rootLift j t))
    (hy : ∀ t, S.extension.rightHom
        (MulAut.conj n (S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite i) t)) =
      S.extension.rightHom (S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite j) t))
    (t : k) :
    MulAut.conj n (S.rootLift i t) = S.rootLift j t := by
  let ζ : k → E := fun t => MulAut.conj n (S.rootLift i t) * (S.rootLift j t)⁻¹
  have hcen (t : k) : ζ t ∈ Subgroup.center E := by
    apply S.mem_center_of_rightHom_eq_one
    simp only [ζ, map_mul, map_inv, hx, mul_inv_cancel]
  have hζx (t : k) : MulAut.conj n (S.rootLift i t) = ζ t * S.rootLift j t := by
    simp only [ζ, inv_mul_cancel_right]
  have hadd (s t : k) : ζ (s + t) = ζ s * ζ t := by
    have h := congrArg (MulAut.conj n) (S.rootLift_add i s t)
    rw [map_mul, hζx, hζx, hζx, ← S.rootLift_add j s t] at h
    have hc : S.rootLift j s * ζ t = ζ t * S.rootLift j s :=
      Subgroup.mem_center_iff.1 (hcen t) _
    have h2 : ζ s * S.rootLift j s * (ζ t * S.rootLift j t) =
        ζ s * ζ t * (S.rootLift j s * S.rootLift j t) := by
      rw [← mul_assoc, mul_assoc (ζ s), hc]
      group
    rw [h2] at h
    exact (mul_right_cancel h).symm
  let c : E := MulAut.conj n (S.corootSection i u) * (S.corootSection j u)⁻¹
  have hc : c ∈ Subgroup.center E := by
    apply S.mem_center_of_rightHom_eq_one
    simp only [c, map_mul, map_inv, S.rightHom_conj_corootSection n i j hx hy, mul_inv_cancel]
  have hsc : MulAut.conj n (S.corootSection i u) = c * S.corootSection j u := by
    simp only [c, inv_mul_cancel_right]
  have hinv (t : k) : ζ ((u : k) ^ 2 * t) = ζ t := by
    have h := congrArg (MulAut.conj n) (S.conj_corootSection_rootLift i u t)
    rw [map_mul, map_mul, map_inv, hsc, hζx, hζx, conj_central_mul hc (hcen t),
      S.conj_corootSection_rootLift j u t] at h
    exact (mul_right_cancel h).symm
  rw [hζx, eq_one_of_add_of_mul_invariant ζ hadd _ hu hinv t, one_mul]

/-- Under the hypotheses of `conj_rootLift_eq`, conjugation by `n` carries `s_i(a)` to
`s_j(a)`. -/
theorem conj_corootSection_eq (n : E) (i j : q.pinning.rootIndex) (u : kˣ)
    (hu : (u : k) ^ 2 ≠ 1)
    (hx : ∀ t, S.extension.rightHom (MulAut.conj n (S.rootLift i t)) =
      S.extension.rightHom (S.rootLift j t))
    (hy : ∀ t, S.extension.rightHom
        (MulAut.conj n (S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite i) t)) =
      S.extension.rightHom (S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite j) t))
    (a : kˣ) :
    MulAut.conj n (S.corootSection i a) = S.corootSection j a := by
  have hx' := S.conj_rootLift_eq n i j u hu hx hy
  have hy' := S.conj_rootLift_eq n ((chevalleySteinbergData CD .atLeastTwo).opposite i)
    ((chevalleySteinbergData CD .atLeastTwo).opposite j) u hu hy (fun t => by
      rw [(chevalleySteinbergData CD .atLeastTwo).opposite_involutive i,
        (chevalleySteinbergData CD .atLeastTwo).opposite_involutive j]
      exact hx t)
  simp only [corootSection_eq, weylLift_eq, map_mul, hx', hy']

/-! ### Weyl transport from a simple root -/

/-- The root lift is the image of the signed Chevalley root point. -/
theorem rightHom_rootLift_eq_map (α : q.pinning.rootIndex) (t : k) :
    S.extension.rightHom (S.rootLift α t) =
      derivedMap (p.derivedCoverChoice d π h) (pinnedSteinbergRoot (G := C) q.pinning M α t) := by
  rw [rightHom_rootLift, pinnedFullSteinbergProjection_rootGenerator]

/-- Every positive root `j` of `C` is `w i` for a simple root `i` and an element `w` of the Weyl
group, and some `n ∈ E` conjugates `x̃_i` and `x̃_{−i}` to `x̃_j` and `x̃_{−j}` up to the kernel of
the projection: `n` lies over the image of the Chevalley point conjugating the rank-one
homomorphism of `i` to that of `j`. -/
theorem exists_conj_rootLift_of_isPos (j : q.pinning.rootIndex) (hj : q.pinning.base.IsPos j) :
    ∃ (i : q.pinning.base.support) (w : q.pinning.rootDatum.weylGroup) (n : E),
      q.pinning.rootDatum.weylGroupToPerm w i = j ∧
      (∀ t, S.extension.rightHom (MulAut.conj n (S.rootLift i t)) =
        S.extension.rightHom (S.rootLift j t)) ∧
      (∀ t, S.extension.rightHom
          (MulAut.conj n (S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite i) t)) =
        S.extension.rightHom
          (S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite j) t)) := by
  have : IsAffineHom M.H.X.hom := M.affine
  obtain ⟨i, w, g, _, hw, _, _, hg⟩ := M.exists_rootRankOne_eq_conj_simple j hj
  obtain ⟨n, hn⟩ := S.extension.rightHom_surjective
    (derivedMap (p.derivedCoverChoice d π h)
      (rationalPoints.map (q.pinning.chevalleyIso M).groupIso.hom g))
  refine ⟨i, w, n, hw, fun t => ?_, fun t => ?_⟩
  · rw [MulAut.conj_apply, map_mul, map_mul, map_inv, hn, rightHom_rootLift_eq_map,
      rightHom_rootLift_eq_map]
    unfold pinnedSteinbergRoot
    rw [← M.rootRankOne_upper, ← M.rootRankOne_upper, hg]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
      map_inv]
    erw [map_mul, map_mul, map_inv]
  · rw [MulAut.conj_apply, map_mul, map_mul, map_inv, hn, rightHom_rootLift_eq_map,
      rightHom_rootLift_eq_map, chevalleySteinbergData_opposite, chevalleySteinbergData_opposite]
    unfold pinnedSteinbergRoot
    rw [← M.rootRankOne_lower, ← M.rootRankOne_lower, hg]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
      map_inv]
    erw [map_mul, map_mul, map_inv]

/-! ### The quadratic form on Weyl-conjugate coroots -/

/-- The pulled-back form takes the same value on Weyl-conjugate coroots of `C`. -/
theorem coverForm_coroot_indexHom (g : RootPairing.Aut q.pinning.rootDatum)
    (hg : g ∈ q.pinning.rootDatum.weylGroup) (i : q.pinning.rootIndex) :
    (coverForm q Q).form
        (q.pinning.rootDatum.coroot (RootPairing.Equiv.indexHom q.pinning.rootDatum g i)) =
      (coverForm q Q).form (q.pinning.rootDatum.coroot i) := by
  have hinv := (isWeylInvariant_iff_coreflection q.pinning (coverForm q Q).form).1
    (coverForm q Q).weyl_invariant
  induction hg using RootPairing.weylGroup.induction generalizing i with
  | mem l =>
    simp only [RootPairing.Equiv.indexHom_apply, RootPairing.Equiv.reflection_indexEquiv,
      RootPairing.coroot_reflectionPerm, hinv]
  | one => simp
  | mul x y hx hy ihx ihy =>
    rw [map_mul, Equiv.Perm.mul_apply, ihx, ihy]

/-- `Q` takes the same value on the matched coroots of `G` of Weyl-conjugate roots of `C`. -/
theorem form_coroot_weylGroupToPerm (w : q.pinning.rootDatum.weylGroup)
    (i : q.pinning.rootIndex) :
    Q.form (p.rootDatum.coroot (q.indexEquiv (q.pinning.rootDatum.weylGroupToPerm w i))) =
      Q.form (p.rootDatum.coroot (q.indexEquiv i)) := by
  rw [← coverForm_coroot, ← coverForm_coroot]
  exact coverForm_coroot_indexHom w.1 w.2 i

/-- `Q` takes the same value on the matched coroots of `G` of opposite roots of `C`. -/
theorem form_coroot_opposite (β : q.pinning.rootIndex) :
    Q.form (p.rootDatum.coroot
        (q.indexEquiv ((chevalleySteinbergData CD .atLeastTwo).opposite β))) =
      Q.form (p.rootDatum.coroot (q.indexEquiv β)) := by
  have hinv := (isWeylInvariant_iff_coreflection q.pinning (coverForm q Q).form).1
    (coverForm q Q).weyl_invariant
  rw [← coverForm_coroot, ← coverForm_coroot, chevalleySteinbergData_opposite, negIndex_apply,
    RootPairing.coroot_reflectionPerm, hinv]

/-! ### The cocycle formula -/

/-- At a positive root over an infinite field, the cocycle formula is transported from the
simple root. -/
theorem corootSection_mul_of_isPos [Infinite k] (j : q.pinning.rootIndex)
    (hj : q.pinning.base.IsPos j) (a b : kˣ) :
    S.corootSection j a * S.corootSection j b =
      S.corootSection j (a * b) *
        S.extension.inl (MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv j))) := by
  obtain ⟨u, hu⟩ := exists_unit_sq_ne_one_of_infinite k
  obtain ⟨i, w, n, hw, hx, hy⟩ := S.exists_conj_rootLift_of_isPos j hj
  have hs := S.conj_corootSection_eq n i j u hu hx hy
  have hQ : Q.form (p.rootDatum.coroot (q.simpleEquiv i)) =
      Q.form (p.rootDatum.coroot (q.indexEquiv j)) := by
    rw [← hw, form_coroot_weylGroupToPerm]
    rfl
  rw [← hs a, ← hs b, ← hs (a * b), ← map_mul, S.corootSection_mul_simple i a b, map_mul, ← hQ]
  congr 1
  rw [MulAut.conj_apply, Subgroup.mem_center_iff.1 (S.inl_mem_center _) n,
    mul_inv_cancel_right]

/-- The cocycle formula passes from a root `β` to its opposite, through
`s_{−β}(a) = s_β(−a⁻¹) s_β(−1)⁻¹` and the bimultiplicativity of the symbol. -/
theorem corootSection_mul_opposite (β : q.pinning.rootIndex) (e : ℤ)
    (hβ : ∀ x y : kˣ, S.corootSection β x * S.corootSection β y =
      S.corootSection β (x * y) * S.extension.inl (MilnorK2.symbol k x y ^ e)) (a b : kˣ) :
    S.corootSection ((chevalleySteinbergData CD .atLeastTwo).opposite β) a *
        S.corootSection ((chevalleySteinbergData CD .atLeastTwo).opposite β) b =
      S.corootSection ((chevalleySteinbergData CD .atLeastTwo).opposite β) (a * b) *
        S.extension.inl (MilnorK2.symbol k a b ^ e) := by
  rw [corootSection_opposite, corootSection_opposite, corootSection_opposite]
  have h1 := hβ (-1) b⁻¹
  have h2 := hβ (-a⁻¹) b⁻¹
  rw [neg_one_mul] at h1
  have h3 : S.corootSection β (-b⁻¹) = S.corootSection β (-1) * S.corootSection β b⁻¹ *
      (S.extension.inl (MilnorK2.symbol k (-1) b⁻¹ ^ e))⁻¹ := by
    rw [h1, mul_inv_cancel_right]
  have hab : -a⁻¹ * b⁻¹ = -(a * b)⁻¹ := by rw [neg_mul, mul_inv]
  have hsym : MilnorK2.symbol k (-a⁻¹) b⁻¹ ^ e * (MilnorK2.symbol k (-1) b⁻¹ ^ e)⁻¹ =
      MilnorK2.symbol k a b ^ e := by
    rw [← neg_one_mul a⁻¹, (MilnorK2.symbol k).map_mul_left, mul_zpow, mul_inv_cancel_comm,
      milnorK2Symbol_inv_left, milnorK2Symbol_inv_right, inv_inv]
  have hc := Subgroup.mem_center_iff.1 (S.inl_mem_center (MilnorK2.symbol k a b ^ e))
  rw [h3]
  calc S.corootSection β (-a⁻¹) * (S.corootSection β (-1))⁻¹ *
        (S.corootSection β (-1) * S.corootSection β b⁻¹ *
          (S.extension.inl (MilnorK2.symbol k (-1) b⁻¹ ^ e))⁻¹ * (S.corootSection β (-1))⁻¹)
      = S.corootSection β (-a⁻¹) * S.corootSection β b⁻¹ *
          (S.extension.inl (MilnorK2.symbol k (-1) b⁻¹ ^ e))⁻¹ *
          (S.corootSection β (-1))⁻¹ := by group
    _ = S.corootSection β (-(a * b)⁻¹) *
          S.extension.inl (MilnorK2.symbol k (-a⁻¹) b⁻¹ ^ e *
            (MilnorK2.symbol k (-1) b⁻¹ ^ e)⁻¹) * (S.corootSection β (-1))⁻¹ := by
        rw [h2, hab, map_mul, map_inv, mul_assoc (S.corootSection β (-(a * b)⁻¹))]
    _ = S.corootSection β (-(a * b)⁻¹) * (S.corootSection β (-1))⁻¹ *
          S.extension.inl (MilnorK2.symbol k a b ^ e) := by
        rw [hsym, mul_assoc, ← hc, ← mul_assoc]

/-- **Steinberg's cocycle formula at every root**:
`s_α(a) s_α(b) = s_α(ab) {a, b}^{Q(α^∨)}`. -/
theorem corootSection_mul (α : q.pinning.rootIndex) (a b : kˣ) :
    S.corootSection α a * S.corootSection α b =
      S.corootSection α (a * b) *
        S.extension.inl (MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv α))) := by
  rcases finite_or_infinite k with hk | hk
  · exact S.corootSection_mul_of_finite α a b
  · by_cases hα : q.pinning.base.IsPos α
    · exact S.corootSection_mul_of_isPos α hα a b
    · obtain ⟨β, hβ, rfl⟩ : ∃ β, q.pinning.base.IsPos β ∧
          (chevalleySteinbergData CD .atLeastTwo).opposite β = α :=
        ⟨(chevalleySteinbergData CD .atLeastTwo).opposite α,
          (RootPairing.Base.IsPos.neg_iff_not q.pinning.base α).2 hα,
          (chevalleySteinbergData CD .atLeastTwo).opposite_involutive α⟩
      rw [form_coroot_opposite]
      exact S.corootSection_mul_opposite β _ (S.corootSection_mul_of_isPos β hβ) a b

end SteinbergTorusCover

/-- **Steinberg's cocycle formula holds at every root** of the simply connected derived cover,
over every field. -/
theorem corootSectionCocycleStatement_holds : CorootSectionCocycleStatement.{u, v} :=
  fun S α a b => S.corootSection_mul α a b

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
