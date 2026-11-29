# Restricted product test functions on the adelic points of an affine group

Let `G` be an affine group scheme of finite type over a number field `F`. This module proves
that a restricted product of local test functions is an adelic test function on `G(𝔸_F)`
(`isAdelicTestFunction_restrictedProduct`): the product of a continuous, compactly supported,
plot-smooth function on the archimedean points, of locally constant compactly supported
functions at finitely many finite places, and of the indicator functions of a family `K` of
compact open subgroups at the other finite places.

## Origin

The module is internal supporting material; its main theorem has no single literature source
in this generality. The mathematical fact is standard. For the points of an integral model,
the space `C_c^∞(G(𝔸_F^∞))` of locally constant compactly supported functions on the finite
adelic points is the restricted tensor product of the spaces `C_c^∞(G(F_v))` with respect to
the idempotents `e_{K_v} = 1_{K_v} / meas(K_v)` of the subgroups `K_v = G(O_v)`, for chosen
right Haar measures on the groups `G(F_v)`: Getz–Hahn, *An Introduction to Automorphic
Representations*, §5.6, isomorphism (5.13) and formula (5.14) (printed p. 151). At the places
where the Haar measure gives `K_v` volume one, the idempotent `e_{K_v}` is the
characteristic function `1_{K_v}` that appears in the theorem. The product of such a
function with a smooth compactly supported function on the archimedean points is a smooth
compactly supported function on `G(𝔸_F)`; these are the test functions `C_c^∞(G(𝔸))` of
Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*, Example 3.1, which
the Library formalizes as `IsAdelicTestFunction`.

The module differs from the cited texts in two ways.

- No integral model is chosen. The subgroups `K_v` are an arbitrary family that is uniformly
  integral, compact and open at every finite place, and contains the component of every adelic
  point at almost every finite place. The lemma
  `eventually_generatorIntegralPoints_subset` recovers from these hypotheses what an integral
  model gives directly: at almost every place, `K_v` contains every local point at which
  finitely many generators of the coordinate ring are integral.
- The local groups `G(F_v)` are not assumed totally disconnected. The lemma
  `isOpen_biStabilizer` obtains the invariance of a locally constant compactly supported
  function under an open subgroup from the tube lemma.

The proofs below are those implemented in the Lean file.

## Notation

- `F` is a number field, `G` an affine group scheme over `Spec F`
  (`[IsAffine G.X.left]`). The hypothesis `[LocallyOfFiniteType G.X.hom]` is added where
  stated.
- `AdelicGroupPoints F G` is `G(𝔸_F)`. `PlaceGroupPoints F G i` is `G(F_i)` for a place `i`;
  the places are `.inl w` for an infinite place `w` and `.inr v` for a finite place `v`.
  `atPlace F G i : G(𝔸_F) → G(F_i)` is the component map `x ↦ x_i`, a continuous
  homomorphism.
- `InfiniteAdelicGroupPoints F G` is `G(F_∞)` and `FiniteAdelicGroupPoints F G` is `G(𝔸_f)`.
  `infinite F G` and `finite F G` are the two components of the homeomorphic isomorphism
  `G(𝔸_F) ≅ G(F_∞) × G(𝔸_f)`; `pair F G a b` is the adelic point with components `a` and `b`,
  and `ofFinite F G b = pair F G 1 b`.
- `AffineCoordinateRing F G.X` is the ring `Γ(G, O_G)` of regular functions with its
  `F`-algebra structure. `G.affinePointEvaluation A x` is the ring homomorphism
  `Γ(G, O_G) → A` of evaluation at a point `x ∈ G(A)`.
- `O_v` is `v.adicCompletionIntegers F`, the ring of integers of the completion `F_v` at a
  finite place `v`. "Almost every finite place" means all finite places outside a finite set
  (the filter `cofinite`).
- `IsAdelicFamily F G x`, for a family `x = (x_i)` of local points, says that for every
  regular function `a`, the value `a(x_v)` lies in `O_v` for almost every finite place `v`.
  For such a family, `glue F G x _` is the adelic point with components `x_i`.
- `IsUniformlyIntegral F G K`, for a family `K` of subgroups `K i ≤ G(F_i)`, says that for
  every regular function `a`, at almost every finite place `v` all values of `a` on
  `K (.inr v)` lie in `O_v`.
- `InfinitePlotSmoothFunctions F G` is the space of plot-smooth functions on `G(F_∞)`
  (a `ℂ`-submodule of the functions `G(F_∞) → ℂ`).
- `IsAdelicTestFunction F G h` says that `h : G(𝔸_F) → ℂ` is continuous, that every slice
  `a ↦ h (pair F G a b)` is plot-smooth, that `h` has compact support, and that `h` is
  invariant under right translation and under left translation by `ofFinite F G l` for `l` in
  an open subgroup of `G(𝔸_f)` (the two subgroups may differ).

The declarations are in the namespace `Langlands.Global.AdelicGroupPoints`.

## Declarations

### Functions fixed by an open subgroup

- `biStabilizer φ` (definition). For a group `H` and `φ : H → ℂ`, the subgroup of the
  `k ∈ H` with `φ(k g) = φ(g)` and `φ(g k) = φ(g)` for every `g ∈ H`. `mem_biStabilizer` is
  this description of membership.
- `isOpen_biStabilizer`. Let `H` be a topological group and let `φ : H → ℂ` be locally
  constant with compact support (`HasCompactSupport φ`: the closure of `{φ ≠ 0}` is compact).
  Then `biStabilizer φ` is open.

  *Proof.* Let `W ⊆ H × H` be the set of pairs `(k, g)` with `φ(k g) = φ(g)` and
  `φ(g k) = φ(g)`. It is open because `φ` is locally constant, and it contains
  `{1} × tsupport φ`. By the tube lemma (`generalized_tube_lemma`), there are open sets
  `u ∋ 1` and `v ⊇ tsupport φ` with `u × v ⊆ W`. Let `k ∈ u ∩ u⁻¹` and `g ∈ H`. If
  `g ∈ tsupport φ`, then `(k, g) ∈ W`. If `g ∉ tsupport φ` and `k g ∈ tsupport φ`, then
  `(k⁻¹, k g) ∈ W` gives `φ(g) = φ(k g)`. If neither lies in `tsupport φ`, both values are
  `0`. The same three cases give `φ(g k) = φ(g)`. So the neighbourhood `u ∩ u⁻¹` of `1` is
  contained in the subgroup `biStabilizer φ`, which is therefore open.

### Integrality on generators

- `affinePointEvaluation_algebraMap`. For an `F`-algebra `A`, a point `x ∈ G(A)` and
  `c ∈ F`, the evaluation at `x` of the constant function `c` is the image of `c` in `A`.
  This is read off from `affineSchemePointEquiv`, which identifies points with `F`-algebra
  homomorphisms.
- `isAdelicFamily_of_generators`. Let `a_1, …, a_m` generate `Γ(G, O_G)` as an `F`-algebra
  (`Algebra.adjoin F (Set.range a) = ⊤`), and let `x = (x_i)` be a family of local points
  such that for each `j`, `a_j(x_v) ∈ O_v` for almost every finite place `v`. Then
  `IsAdelicFamily F G x`.

  *Proof.* By induction on the subalgebra generated by the `a_j`: the set of regular
  functions with almost everywhere integral values on `x` contains the generators, is closed
  under sums and products, and contains the constants `c ∈ F`, because `c` is integral at
  almost every place (apply `eventually_atPlace_evaluation_mem` to the adelic point `1` and
  the constant function `c`, and use `affinePointEvaluation_algebraMap`).
- `generatorIntegralPoints F G a v` (definition). For regular functions `a_1, …, a_m` and a
  finite place `v`, the set of `y ∈ G(F_v)` with `a_j(y) ∈ O_v` for every `j`.
- `eventually_generatorIntegralPoints_subset`. Let `a_1, …, a_m` generate `Γ(G, O_G)` as an
  `F`-algebra and let `U v ⊆ G(F_v)` be sets, one for every finite place `v`, such that for
  every adelic point `x`, `x_v ∈ U v` for almost every `v`. Then
  `generatorIntegralPoints F G a v ⊆ U v` for almost every `v`.

  *Proof.* Suppose the inclusion fails at infinitely many places. At each such place `v`
  choose `y_v ∈ generatorIntegralPoints F G a v` with `y_v ∉ U v`; at every other place,
  finite or infinite, put `y_i = 1`. Each generator is integral on this family at almost
  every finite place: at the chosen places by the choice of `y_v`, and at the others because
  the adelic point `1` has integral coordinates almost everywhere. By
  `isAdelicFamily_of_generators` the family glues to an adelic point `x` with `x_v = y_v`
  (`atPlace_glue`). Then `x_v ∉ U v` at infinitely many places, a contradiction.

### The open subgroup `Ω`

- `offSubgroup F G S U` (definition). For a finite set `S` of finite places and subgroups
  `U p ≤ G(F_p)`, one for every finite place `p`, the subgroup of the `y ∈ G(𝔸_F)` with
  `y_p ∈ U p` for every finite place `p ∉ S`. `coe_offSubgroup` is this description of the
  underlying set.
- `isOpen_offSubgroup`. Let `G` be locally of finite type. Suppose every `U p` is open and,
  for every adelic point `x`, `x_p ∈ U p` for almost every `p`. Then `offSubgroup F G S U`
  is open.

  *Proof.* The coordinate ring is a finitely generated `F`-algebra, so it has generators
  `a_1, …, a_m`. By `eventually_generatorIntegralPoints_subset` and because the coordinates
  `a_j(1)` of the adelic point `1` are finite adeles, there is a finite set `T` of finite
  places such that for `v ∉ T`: `generatorIntegralPoints F G a v ⊆ U v`, and the
  `v`-component of `a_j(1)` is in `O_v` for all `j`. Let `N` be the set of adelic points `y`
  such that the `v`-component of the adele `a_j(y)` is in `O_v` for all `j` and all
  `v ∉ T`, and `y_v ∈ U v` for all `v ∈ T`. The first condition is open because
  `y ↦ a_j(y)` is continuous into the adeles and the set of finite adeles integral outside
  `T` is open (`RestrictedProduct.isOpen_forall_imp_mem`, valid because `T` is finite and
  each `O_v` is open); the second is a finite intersection of open conditions. So `N` is an
  open set containing `1`. If `y ∈ N` and `p` is any finite place, then `y_p ∈ U p`: for
  `p ∈ T` by definition, and for `p ∉ T` because `a_j(y_p)` is the `p`-component of
  `a_j(y)` (`atPlace_evaluation`), so `y_p ∈ generatorIntegralPoints F G a p ⊆ U p`. Hence
  `N ⊆ offSubgroup F G S U`, and a subgroup containing a neighbourhood of `1` is open.

### Compactness

- `continuous_glue_subtype`. Let `C i ⊆ G(F_i)` be sets, one for every place `i`, such that
  for every regular function `a`, at almost every finite place `v` all values of `a` on
  `C (.inr v)` lie in `O_v`. Then every family `k = (k_i)` with `k_i ∈ C i` is adelic, and
  the map `k ↦ glue F G k _` from `∏_i C i` (product topology) to `G(𝔸_F)` is continuous.

  *Proof.* This is the argument of the Library construction
  `IsUniformlyIntegral.compactProductLift`, with sets in place of subgroups. Continuity into
  `G(𝔸_F)` is tested on every regular function `a` (`continuous_affinePoints_iff`). The
  component of `a(glue k)` at a place `i` is `a(k_i)` (`glue_evaluation`), continuous in
  `k`. The infinite part of the adele `a(glue k)` is continuous as a map into a finite
  product. For the finite part, let `S_a` be the cofinite set of finite places at which `a`
  is integral on `C`; the finite part factors through the restricted product with respect to
  the principal filter of `S_a`, into which a map is continuous as soon as all its components
  are (`RestrictedProduct.continuous_rng_of_principal_iff_forall`), followed by the
  continuous inclusion into the finite adeles.
- `isCompact_setOf_forall_atPlace_mem`. With `C` as in `continuous_glue_subtype`, suppose in
  addition that every `C i` is compact. Then `{y ∈ G(𝔸_F) | y_i ∈ C i for every place i}` is
  compact.

  *Proof.* This set is the image of the compact space `∏_i C i` under the continuous map of
  `continuous_glue_subtype`: an adelic point `y` with `y_i ∈ C i` is the glueing of its own
  components (`ext_atPlace`, `atPlace_glue`).

### The main theorem

`isAdelicTestFunction_restrictedProduct`. Let `G` be locally of finite type. Let

- `K` be a family of subgroups `K i ≤ G(F_i)`, indexed by all places, with
  `IsUniformlyIntegral F G K`, such that for every adelic point `x`, `x_p ∈ K (.inr p)` for
  almost every finite place `p`, and such that `K (.inr p)` is open and compact for every
  finite place `p`;
- `S` be a finite set of finite places;
- `φInf : G(F_∞) → ℂ` be continuous, with compact support, and in
  `InfinitePlotSmoothFunctions F G`;
- `φ p : G(F_p) → ℂ` be functions, one for every finite place `p`, such that `φ p` is locally
  constant with compact support for `p ∈ S`.

Let `Ω = {y | y_p ∈ K (.inr p) for every finite place p ∉ S}` and

`h(y) = φInf(infinite F G y) · ∏_{p ∈ S} φ p (y_p)` for `y ∈ Ω`, and `h(y) = 0` for `y ∉ Ω`.

Then `IsAdelicTestFunction F G h`. In Lean, `h` is the indicator function
`Set.indicator Ω (fun y => φInf (infinite F G y) * ∏ p ∈ S, φ p (atPlace F G (.inr p) y))`;
a function `f` satisfies the Library predicate `IsAdelicInfiniteFactorization F G S φInf φ
(fun p => K (.inr p)) f` exactly when `f = h`. The subgroups `K (.inl w)` at the infinite
places enter only through `IsUniformlyIntegral`, which does not constrain them. The functions
`φ p` for `p ∉ S` do not enter.

*Proof.* Write `ψ(y) = φInf(infinite F G y) · ∏_{p ∈ S} φ p (y_p)`, so `h` is `ψ` on `Ω` and
`0` outside.

1. **Continuity.** `Ω = offSubgroup F G S (fun p => K (.inr p))` is an open subgroup by
   `isOpen_offSubgroup`, hence also closed. `ψ` is continuous, because `φInf`, the locally
   constant `φ p` for `p ∈ S`, and the maps `infinite` and `atPlace` are. The indicator of a
   continuous function on a clopen set is continuous (`IsClopen.continuous_indicator`).
2. **An open set of translations fixing `h`.** Let `M` be the set of `m ∈ Ω` with
   `m_p ∈ biStabilizer (φ p)` for every `p ∈ S`. It is open by step 1,
   `isOpen_biStabilizer` and the continuity of `atPlace`, and contains `1`. If `m ∈ M` has
   trivial infinite part, then for every `g`: `ψ(m g) = ψ(g)` and `ψ(g m) = ψ(g)`, because
   `infinite` and `atPlace` are homomorphisms; and `m g ∈ Ω ⇔ g ∈ Ω ⇔ g m ∈ Ω`, because
   `Ω` is a subgroup containing `m`. So `h(m g) = h(g) = h(g m)`.
3. **Invariance under an open subgroup of `G(𝔸_f)`.** Let `L` be the set of `l ∈ G(𝔸_f)`
   with `h(ofFinite l · g) = h(g) = h(g · ofFinite l)` for every `g`. It is a subgroup. It
   contains the preimage of `M` under the continuous map `ofFinite`, by step 2, since
   `ofFinite l` has trivial infinite part; this preimage is an open set containing `1`. So
   `L` is an open subgroup, and it serves for both the right invariance and the left
   invariance.
4. **Slices.** Fix `b ∈ G(𝔸_f)`. For `a ∈ G(F_∞)`, the component of `pair F G a b` at a
   finite place does not depend on `a` (`atFinitePlace_eq_finite`, `finite_pair`), and its
   infinite part is `a`. Hence the slice `a ↦ h(pair F G a b)` equals `c · φInf` with the
   constant `c = ∏_{p ∈ S} φ p ((pair F G 1 b)_p)` if `pair F G 1 b ∈ Ω`, and `c = 0`
   otherwise. It is plot-smooth because `InfinitePlotSmoothFunctions F G` is a submodule.
5. **Compact support.** Put `C (.inl w) =` the image of `tsupport φInf` under the component
   map `G(F_∞) → G(F_w)`, `C (.inr p) = tsupport (φ p)` for `p ∈ S`, and
   `C (.inr p) = K (.inr p)` for `p ∉ S`. Every `C i` is compact. For a regular function,
   the values on `C (.inr v)` are integral at almost every `v`: this is the uniform
   integrality of `K` at the places outside the finite set `S`. By
   `isCompact_setOf_forall_atPlace_mem`, the set `{y | y_i ∈ C i for all i}` is compact. If
   `h(y) ≠ 0`, then `y ∈ Ω`, `φInf(infinite F G y) ≠ 0` and `φ p (y_p) ≠ 0` for `p ∈ S`, so
   `y_i ∈ C i` for all `i` (at an infinite place by
   `atInfinitePlace_eq_atPlace_infinite`). So `h` vanishes outside a compact set.
