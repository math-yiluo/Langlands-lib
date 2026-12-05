# Root values of a quasi-split Chevalley point in Chevalley–Steinberg coordinates

Source: Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:

- the isomorphisms (2.6.1) and (2.6.2) and the types R1, R2 and R3 of
  relative roots, §2.6(c), printed pp. 95–97 (PDF pp. 126–128);
- the group `U_{ℓ/k}` of (2.7.2) and Fact 2.7.1, printed p. 110 (PDF
  p. 141);
- Lemma 2.9.14, Definition 2.9.15 and Construction 2.9.16 with the
  isomorphisms (2.9.2) and (2.9.3), printed pp. 116–117 (PDF pp. 147–148);
- Construction 6.1.17, Proposition 6.1.19, Definition 6.1.20 and
  Construction 6.1.21, printed pp. 205–208 (PDF pp. 236–239).

The 1 November 2024 corrections, `kaletha-prasad-2024-corrections`, change
none of these passages.

## Setting

`QuasiSplitChevalleySteinbergValuationStatement` quantifies over

- fields `k` and `K` with `K/k` finite Galois;
- a group `G` over `k` with affine structure morphism;
- a discrete valuation `v` of `k` onto `ℤ ∪ {∞}` (`hv`) whose valuation
  ring is Henselian (`hH`);
- `B : IntegerValuationBuildingData v G`, which carries a maximal split torus
  `S` of the connected reductive group `G` (`B.S`, with inclusion `B.i`) and
  its apartment;
- a Galois-compatible pinning `P : GaloisCompatiblePinningData k K G` whose
  torus `T` represents the centralizer of `S` (`hj`) as a closed subgroup
  (`hjc`).

The point `o` is `B.chevalleyPoint hv hH P hj hjc`, the Library's unadjusted
Chevalley point of the pinning. Its root function family
(`IntegerValuationBuildingData.chevalleyRootFunctionFamily`) descends the
split Chevalley origin of `P.pinning` over `K`, which is fixed by
`Gal(K/k)`. For a character `a` of `S` and `g ∈ G(k)`, `o.val a g` is the
value at the base change of `a` of the image of `g` in `G(K)`
(`RootFunctionFamily.fieldRestrict`). On the root group of a relative root
it is the attained cutoff of `torusRestrictedRootFunctionFamily`. By
`mem_torusRestrictedRootDepthSubgroup_iff_coordinate_bounds`, if the image of
`g` is the product of points `X_j ∈ U_{b_j}(K)` over the absolute roots `b_j`
whose restriction to `S` is `m_j a` with `m_j > 0`, then
`r ≤ o.val a g` holds exactly when `m_j r ≤ φ_{b_j}(X_j)` for all `j`, where
`φ` is the upper split valuation. This is the descent formula of
Construction 6.1.21. At the identity the value is `∞`. So `o` is KP's Chevalley valuation in the
form of Construction 6.1.21 (Definition 6.1.20).

`ω` is `henselianSeparableAddValuation v hH K`, the unique extension of the
valuation of `k` to `K`, with values in `ℝ ∪ {∞}`. An absolute root `α`
(an element of `P.pinning.rootIndex`) is a lift of the character `a` of `S`
(`IsLift α a`) when its restriction along `S_K → T_K` is the base change of
`a`. `IsConjugateList l α` says that the list `l` of elements of `Gal(K/k)`
contains exactly one element carrying `α` to each of its Galois conjugates:
a list of representatives of `Gal(K/k)/Gal(K/k)_α`. The point
`(x α).rationalPoint t` is `x_α(t) ∈ U_α(K)`, `rationalConjugate k K G σ` is
the action of `σ` on `G(K)`, and `rationalExtend k K G` is the inclusion
`G(k) → G(K)`.

## Statement

Let `x` be a Chevalley–Steinberg system (`IsChevalleySteinbergSystem`) that
refines the weak Chevalley system of the pinning (`RefinesPinning`), in the
sense of the module `ChevalleySteinbergSystem`. Then:

1. **Type R1.** Let `a` be a relative root such that `2a` is not a root and
   `a` is not twice a root, `α` a lift of `a`, and `t ≠ 0` an element of the
   field of definition `k_α = K^{Gal(K/k)_α}` of `α`. If `g ∈ G(k)` has image
   `∏_{σ ∈ l} σ(x_α(t))` in `G(K)`, then `o.val a g = ω(t)`.
2. **Type R2.** Let `α ≠ α'` be lifts of `a` whose sum `δ` is a root (so `a`
   is multipliable and `δ` lifts `2a`), and `l` a list of representatives
   for the conjugates of `δ`.
   - If `g ∈ G(k)` has image `∏_{σ ∈ l} σ(x_{α'}(s') x_α(s) x_δ(t))`, then
     for every real `r`, `r ≤ o.val a g` holds exactly when `2r ≤ ω(t)`;
     that is, `o.val a g = ω(t)/2`.
   - If `t ≠ 0` and `g ∈ G(k)` has image `∏_{σ ∈ l} σ(x_δ(t))`, then
     `o.val (2a) g = ω(t)`.

## Relation to the source

KP Construction 6.1.17 defines `φ_a` on `U_a(k)` through the isomorphisms
(2.9.2) and (2.9.3) of Construction 2.9.16, built from a
Chevalley–Steinberg system refining the given weak one, which exists by
Lemma 2.9.14. On `k`-points these isomorphisms are the products in the
statement.

- For `a` of type R1, (2.9.2) composes (2.6.1) with the map `G_a → U_α` with
  differential `X_α`. On `k`-points it sends `t ∈ k_α` to the product of the
  conjugates `σ(x_α(t))` over `σ ∈ Θ/Θ_α`, and `φ_a` is `ω` of `t`.
- For `a` of type R2, (2.9.3) splices `x_α`, `x_{α'}` and `x_δ` into an
  isomorphism of the group `U_{k_α/k_δ}` of (2.7.2) onto `U_α U_{α'} U_δ` and
  composes with (2.6.2). On `k`-points it sends `(u, v)` to the product over
  `σ ∈ Θ/Θ_δ` of the conjugates of the point of `U_α U_{α'} U_δ` given by
  the unipotent `SU₃` matrix of §2.7 with entries `±u` and `±ū` next to the
  diagonal and corner entry `v`. Its coordinates for the two simple factors
  have valuation `ω(u)`, and its coordinate for `δ` has valuation `ω(v)` in
  either order of the two simple factors (see below). KP set
  `φ_a((u, v)) = ω(v)/2` and `φ_{2a}((0, v)) = ω(v)`, which are the values
  in the statement.

The statement writes the point of `U_α U_{α'} U_δ` in the fixed order
`x_{α'}(s') x_α(s) x_δ(t)`. Since both `α` and `α'` range over all lifts,
both orders occur. The value `ω(t)/2` is correct in either order, and it
agrees with the descent formula of Construction 6.1.21. The reasons are the
following.

- Let `τ ∈ Θ_δ` exchange `α` and `α'`. The Chevalley–Steinberg properties
  give `τ(x_α(s)) = x_{α'}(τs)`, `τ(x_{α'}(s')) = x_α(τs')` and
  `τ(x_δ(t)) = x_δ(-τt)` (Lemma 2.9.14, with `ε(τ) = -1`). The factors of
  the product for different representatives lie in commuting root groups, and
  the decomposition is unique. So rationality of `g` gives `s' = τs` and
  `t + τt = N sτs` for the structure constant `N = ±1` of the commutator
  of `x_α` and `x_{α'}`. Hence `ω(s') = ω(s)` and `ω(t) ≤ 2ω(s)`.
- In the other order the coordinate of `δ` is `t - Nss' = -τt`, of the same
  valuation, so the value `ω(t)/2` does not depend on the order.
- Construction 6.1.21, which is how the Library defines `o`, gives
  `min(ω(s), ω(s'), ω(t)/2)` on these coordinates. By the two previous
  points this minimum is `ω(t)/2`.

KP remark that the functions `φ_a` depend only on the weak
Chevalley–Steinberg system, and not on the refinement or on the lifts. The
statement quantifies over every Chevalley–Steinberg system refining the
pinning, every lift, and every list of representatives. Hence the value is
the same for all these choices.

KP §6.1(b) treat a quasi-split semisimple group. The statement allows a
connected reductive group, because the root groups and the
Chevalley–Steinberg conditions come from the simply connected cover of the
derived group. A Galois-compatible pinning whose torus is the centralizer of
the maximal split torus exists only for a quasi-split group.

The statement does not assert that every point of `U_a(k)` or `U_{2a}(k)`
has one of these forms (the surjectivity in (2.6.1) and (2.6.2)), and it
does not treat the adjusted Chevalley valuation of Construction 6.1.18. That
`o` lies in the apartment, the content of Proposition 6.1.19 for this
point, is the Library's `chevalleyRootFunctionFamily_mem`. The module
states the assertions and does not prove them.
