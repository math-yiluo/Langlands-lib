# Towers of highest derivatives

Module `Langlands.AllFieldBZ.Representation.Derivative.HighestDerivativeTower`, namespace
`Langlands.AllFieldBZ.Derivative`. Throughout, `F : LocalFieldPackage.{uF}` is a
nonarchimedean local field of any characteristic with topological data `T`, and `ψ` is a
nontrivial unitary additive character of `F`. `D^j` denotes the all-field
Bernstein–Zelevinsky derivative `generalLinearDerivative T ψ n j hj` of the module
`Langlands.AllFieldBZ.Representation.Derivative.Iteration`, from representations of `GL_n` to
representations of `GL_(n-j)`.

This notion is unrelated to the p-adic `Langlands.Derivative.HighestDerivativeChain`, which is
list-based.

## The tower predicate

`HighestDerivativeTower T ψ n Q` is the inductive predicate on smooth representations `Q` of
`GL_n(F)` with two constructors:

- `line`: `n = 0` and `Module.finrank ℂ Q = 1`;
- `step`: for some `k ≤ n`, `D^j Q` is `Subsingleton` for every `k < j ≤ n`, and `D^k Q` has a
  tower (at rank `n - k`).

So a tower records that taking a derivative of highest order repeatedly reaches a line at
`GL_0`. The order `k = 0` is allowed in `step`; it never helps since `D^0` is the identity, but
it keeps the binary-product step uniform.

## Results

- `HighestDerivativeTower.of_iso`, `rankCast`: towers transfer along isomorphisms of smooth
  representations and along rank transport `generalLinearRankCast`.
- `HighestDerivativeTower.binaryProduct_step` and `binaryProduct`: if `A` (rank `a`) and `B`
  (rank `b`) have towers, the binary normalized product `A × B`
  (`T.binaryNormalizedProductFunctor a b`) has a tower. If the derivatives of `A` above order `r`
  and of `B` above order `s` vanish, `HighestProduct.subsingleton_above` gives vanishing of the
  derivatives of `A × B` above `r + s`, and `HighestProduct.highestIso` identifies
  `D^(r+s)(A × B)` with `D^r A × D^s B`; induction on both towers finishes. At two lines, the
  rank-zero product is the tensor product (`binaryZeroZeroTensorEquiv`), of dimension
  `1 · 1 = 1`.
- `subsingleton_of_forall_generalLinearDerivative_pos`: at positive rank, a representation all
  of whose positive-order derivatives vanish is zero. This restates
  `Mirabolic.subsingleton_of_forall_mirabolicDerivative` (Bernstein–Zelevinsky 1977, §3.5) for
  the restriction to the mirabolic subgroup.
- `Langlands.Derivative.OrderedCuspidalProductNondegeneracy.nontrivial_of_isIrreducible`: an irreducible representation (Mathlib's
  `Representation.IsIrreducible`) is nonzero.
- `HighestDerivativeTower.of_isIrreducible`: assuming
  `GeneralLinearHighestDerivativeIrreducibility F T` (the first assertion of Zelevinsky 1980,
  Theorem 8.1, stated in
  `Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearHighestDerivativeIrreducibilityStatement`),
  every irreducible smooth representation `π` of every `GL_N(F)` has a tower. Proof by strong
  induction on `N`: at `N = 0` an irreducible representation is a line
  (`Classification.SegmentProductRankZero.finrank_one_of_irreducible`). At `N > 0`, let `k` be
  the largest `j ≤ N` with `D^j π ≠ 0` (`Nat.findGreatest`; `j = 0` qualifies). Then `k > 0`, by
  the previous vanishing result, so the hypothesis makes `D^k π` irreducible of smaller rank,
  and induction applies.
- `HighestDerivativeTower.normalizedProduct`: if every irreducible representation of every
  `GL_N(F)` has a tower, then so does every normalized product
  `(T.normalizedProductInductionFunctor B).obj σ` of irreducible representations `σ i` over a
  nonempty block shape `B`, that is, one with `B.length = l + 1` for some `l`; the empty
  product of rank zero is not covered. Induction on `l`: a single block is identified with its
  universe lift (`OrderedCuspidalProductNondegeneracy.singletonProductLiftIso`), and a longer
  product is the binary product of its head block and the product of its tail blocks.
- `HighestDerivativeTower.exists_functor`: a tower of `Q` gives a functor `J` from smooth
  representations of `GL_n(F)` to smooth representations of `GL_0(F)` such that
  1. `J` maps short exact sequences of intertwiners to short exact sequences
     (`Langlands.Derivative.Mirabolic.MapsShortExactIntertwiners`);
  2. `Module.finrank ℂ (J.obj Q) = 1`;
  3. for every smooth character `η` of `Fˣ` and every `A`, `J` of the twist of `A` by `η ∘ det`
     is linearly equivalent to `J.obj A`.

  `J` is the composite of the derivatives along the tower. Exactness comes from the exactness
  of each derivative (`generalLinearDerivativeExactness`) and closure of the exactness
  predicate under composition; the twist statement comes from
  `CharacterTwist.generalLinearDerivativeTwistIso`, which commutes each derivative with the
  twist, and at `GL_0` the twist does not change the underlying space.

## Relation to the literature

Taking highest derivatives of a product of irreducible representations and inducting on the
rank is the argument of Zelevinsky 1980, Proposition 8.4 (printed p.196), which combines
Theorem 8.1 (irreducibility of highest derivatives) with Bernstein–Zelevinsky 1977, 4.6 (the
highest derivative of a product is the product of the highest derivatives); the tower
packages that induction. The binary product step is
Bernstein–Zelevinsky 1977, Lemma 4.5 and Corollary 4.6, as recorded in the paired page of
`Langlands.AllFieldBZ.Representation.Derivative.HighestProduct`. The Lean route above is the
proof; the citations supply no step of it.
