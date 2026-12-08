# Local data of a presented cover and the canonical adelic covers

Module `Langlands.Covering.BrylinskiDeligne.SplitAdelicCoverLocalData`.

## Mathematical background

Let `F` be a global field, `G` a linear algebraic group over `F` and `𝓔` a multiplicative
`K₂`-torsor on `G`. Brylinski and Deligne attach to these data a topological central extension
of the adelic group `G(𝔸)` by the group `μ` of roots of unity of `F`, canonically split over
`G(F)` (Brylinski–Deligne, *Central extensions of reductive groups by K₂*, Publ. Math. IHÉS 94
(2001), §10.4, diagram (10.4.3), printed p. 70). Its local ingredient at a place `v` is the
central extension (10.7.2) of `G(F_v)` by the group `K₂^cont(F_v)`, which Construction 10.3
(printed p. 69) deduces from `𝓔` itself by pushing `K₂(F_v)` out to `K₂^cont(F_v)`. At a
noncomplex place `v`, `K₂^cont(F_v)` is the finite group `μ_v` of roots of unity of `F_v`, the
push-out is along the Hilbert symbol (§10.1, printed p. 69), and the factor of `v` in the map
(10.4.1) from the local kernels to `μ` is the `[μ_v : μ]`-th power. At a complex place
`K₂^cont(F_v)` is trivial, §10.4 defines `μ_v` to be trivial, and the place contributes `1` to
(10.4.1). Sections 10.5–10.7 (printed pp. 70–72) lift `G(𝒪_v)` into the local extensions at
almost all places and obtain (10.4.3) as an inductive limit.

Gan and Gao state the result for a number field `k` and a positive integer `n` with
`|μ_n(k)| = n` (Gan–Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
Astérisque 398 (2018), §13.1, printed pp. 243–244): local covers `G̃_v` of degree `n` at all
places, splittings `s_v : G(𝒪_v) → G̃_v` at almost all places, the adelic cover
`G̃(𝔸) = ∏'_v G̃_v / {(ζ_v) ∈ ⊕_v μ_n(k_v) : ∏_v ζ_v = 1}`, a central extension of `G(𝔸)` by
`μ_n(k)`, the inclusions of the local covers, and a splitting `i : G(k) → G̃(𝔸)`.

In the Library, a cover of the points of a split group over a field is presented by generators
and relations (`SplitK2Cover.SteinbergTorusCover`), and the base change of a cover `S` of `G(k)`
to an extension `K / k` is recorded as *local data* (`SplitAdelicCover.LocalData S K EK`): base
changes `p_K` and `q_K` of the split pinning and of the derived-cover pinning, Chevalley Lie data
and a Chevalley model over `K`, a presented cover of `G(K)` by `K₂(K)` carried by the group
`E_K` for the base-changed bisector datum, and a change of field from `S` to it
(`SteinbergTorusCover.FieldChange`). The modules `NumberFieldSplitAdelicCover` and
`FunctionFieldSplitAdelicCover` follow the normalization of Gan–Gao, for number fields and for
function fields of curves over finite fields: the degree `n` is fixed, and the local symbols are
the Hilbert symbols of degree `n` with values in the `n`-th roots of unity of the global field.
They build the adelic cover from a family of local data, one at each place, taken as an argument.
This module shows that such data exist and fixes a choice of them, so that every presented cover
over a number field, or over a function field of a curve over a finite field, has an adelic cover
with no further input.

## Declarations

### Existence of local data (namespace `Langlands.Covering.BrylinskiDeligne.SplitAdelicCover`)

The setting is that of `SplitAdelicCover.LocalData`: a field `k`, a split group `G` over `k` with
split pinning `p`, a simply connected derived cover with pinning `q`, Chevalley Lie data `CD` and
a Chevalley model `M`, a Weyl-invariant quadratic form `Q` with bisector datum `δ`, and a cover
`S : SteinbergTorusCover q M δ E`.

* `LocalDatum S K`: a structure bundling a group `carrier` in the universe of `K`, its group
  structure `group` (declared an instance) and local data `data : LocalData S K carrier`. It
  exists so that the group carrying the cover over `K` can be chosen together with the data.
* `nonempty_localDatum S K hk`: if `k` satisfies Steinberg's condition for the root system of the
  cover (`hk : SteinbergFieldCondition q`: `k` is infinite, or finite with more than four
  elements and, when some simple root is orthogonal to all others, not with nine elements), then
  `S` has local data over every field extension `K` of `k`.
* `localDatum S K hk`: a choice of such local data (by `Classical.choice`).
* `nonempty_localDatum_of_infinite S K`: for an infinite field `k`, which satisfies Steinberg's
  condition, `S` has local data over every field extension `K` of `k`.

### Number fields (namespace `Langlands.Covering.BrylinskiDeligne.NumberFieldSplitAdelicCover`)

For a number field `K` and a cover `S` of `G(K)` as above:

* `localDatum S v`: the chosen local data of `S` over the completion `placeCompletion K v` at the
  place `v : NumberFieldPlace K`; a number field is infinite, so Steinberg's condition holds.
* `localData S v`: its data, a family over all places `v` of the form taken by the module
  `NumberFieldSplitAdelicCover`.

For moreover a positive integer `n` (`[NeZero n]`) with `hζ : (primitiveRoots n K).Nonempty`:

* `canonicalCover hζ S`: the adelic cover `Cover hζ (localData S) integralLiftStatement`, where
  `integralLiftStatement` (module `NumberFieldIntegralLiftProof`) proves the statement
  `IntegralLiftStatement`: for every family of local data, the integral subgroups of the local
  covers at almost all places meet `μ_n(K)` trivially.
* `canonicalCover_central_and_rationalLift_injective hζ S`: the image of `μ_n(K)` under
  `(extension hζ (localData S) integralLiftStatement).inl` lies in the centre of
  `canonicalCover hζ S`, and the splitting
  `rationalLift hζ (localData S) integralLiftStatement` of `G(K)` into it is injective.

### Function fields (namespace `Langlands.Covering.BrylinskiDeligne.FunctionFieldSplitAdelicCover`)

* `infinite_of_ratFuncAlgebra k`: a field `F` with an algebra structure over the rational
  function field `k(t)` is infinite, since it contains the image of the polynomial ring `k[t]`;
  in particular every function field over a finite field is infinite.
* `localDatum k S v` and `localData k S v`: for a field `F` with algebra structures over `k` and
  over `k(t)` and a cover `S` of `G(F)` as above, the chosen local data of `S` over the completion
  `curvePlaceCompletion v` at each place `v : AlgebraicCurve.Place k F`, and their data, a family
  of the form taken by the module `FunctionFieldSplitAdelicCover`. These two definitions use no
  other structure of `F`; the finiteness of `k` and the function-field structure enter with
  `canonicalCover`.
* For a function field `F` over a finite field `k` (`[Finite k]`,
  `[IsScalarTower k (RatFunc k) F]`, `[FunctionField k F]`), `n` with `[NeZero n]` and
  `hζ : (primitiveRoots n F).Nonempty`: `canonicalCover k hζ S`, the adelic cover
  `Cover k hζ (localData k S) integralLiftStatement` with `integralLiftStatement` from the module
  `FunctionFieldSplitAdelicCoverIntegralLift`; and
  `canonicalCover_central_and_rationalLift_injective k hζ S`, as for number fields: the image of
  `μ_n(F)` lies in the centre and `rationalLift` is injective.

As in `FunctionFieldSplitAdelicCover`, the field structures and `F`-algebra structures of the
completions are the named families `curvePlaceCompletionField` and `curvePlaceCompletionAlgebra`
of the module `FunctionFieldTorusAdelicCover`, used here as local instances (priority 2000), so
that the family `localData k S` has the type that `Cover` expects.

## Proofs

`nonempty_localDatum` assembles the data from results of the Library:

1. `SplitPinning.baseChangeExists` (module `SplitPinningBaseChangeProof`) gives a base change
   `p_K` of the split pinning `p`.
2. `SplitPinning.DerivedCoverPinning.baseChangeExists` (module
   `DerivedCoverPinningBaseChangeProof`) gives a base change `q_K` of `q` over `p_K`.
3. `nonempty_steinbergTorusCover` (module `SplitK2CoverExistence`), applied to the pinning of
   `q_K`, its Chevalley model `SplitPinning.chevalleyGroup` (module `PinnedChevalleyModel`, with
   the Chevalley Lie data `chevalleyLieData` of that module) and the base-changed bisector datum
   `δ.baseChange p_K`, gives a group `E_K` and a presented cover `S_K` of `G(K)`.
4. `SteinbergTorusCover.fieldChangeExists` (module `SplitK2CoverFieldChangeProof`) gives a change
   of field from `S` to `S_K` under Steinberg's condition `hk`.

These are the fields of an element of `LocalData S K E_K`, and with the carrier `E_K` they form
an element of `LocalDatum S K`. `localDatum` applies `Classical.choice` to
`nonempty_localDatum`. `nonempty_localDatum_of_infinite` applies `nonempty_localDatum` with the
first alternative of `SteinbergFieldCondition`, the instance `Infinite k`.

At the places of a number field, `localDatum` is `SplitAdelicCover.localDatum` with the first
alternative of Steinberg's condition; the instance `Infinite K` is found by type class
resolution, a number field having characteristic zero. At the places of a function field the
alternative is `infinite_of_ratFuncAlgebra k`, proved by `Infinite.of_injective` for the composite
`k[t] → k(t) → F`: it is injective since `k[t] → k(t)` is (`RatFunc.algebraMap_injective`) and a
ring map out of a field is. `localData` is the field `data` of `localDatum`, and `canonicalCover`
is an abbreviation. Each theorem `canonicalCover_central_and_rationalLift_injective` is the pair
of the theorems `central` and `rationalLift_injective` of the module `NumberFieldSplitAdelicCover`,
respectively `FunctionFieldSplitAdelicCover`, applied to the family `localData S`
(respectively `localData k S`) and to `integralLiftStatement`.

## Relation to the sources

The canonical cover depends on the chosen local data, and this module does not prove that the
covers built from different choices are isomorphic. In Brylinski–Deligne the local extension at
each place is deduced from the torsor `𝓔` itself (Construction 10.3), so their construction
involves no such choice; the presented model of the Library replaces it by a chosen base change
of the pinnings, a chosen presented cover over each completion and a chosen change of field. The
covers here are those of split connected reductive groups presented as in the Library, not those
of arbitrary linear algebraic groups as in Brylinski–Deligne §10.4; the kernel is `μ_n` of the
global field for a fixed `n`, as in Gan–Gao §13.1, rather than the full group `μ` of roots of
unity; and the topology on the adelic cover is not constructed in this module.
