# Proof of separation and fixed-radius sums from counted elliptic rows

`ellipticSeparation` proves `EllipticSeparationStatement` from the module
`Langlands.Stabilization.Spectral.EllipticSeparation`. Its hypotheses
include `SliceInputs`, `ProperSliceSeparationStatement` and
`FixedRadiusStatement`, and the proof uses all three. The work is to
derive, from `HasEllipticSelection`, the two families of trace-norm
estimates that `ProperSliceSeparationStatement` requires for each test.
The same estimates give the label bound that `FixedRadiusStatement`
requires. The argument concerns the formal reduction only. Its
relation to Mœglin and Waldspurger, X.5.1, is described on the page of
the statement.

## A compact level fixing the test

The private lemma `compactFixer` starts from an adelic test function $f$.
The third component of `IsAdelicTestFunction` gives an open subgroup $U$
of the finite adelic points with $f(kg)=f(g)$ for $k\in U$. Intersect $U$
with `FiniteAdelicGroupPoints.compactOpenSubgroup`. The intersection $C$
is an open subgroup. It is closed, as every open subgroup is, and lies
inside a set that `FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup`
shows to be compact, so $C$ is compact. Its image under the continuous
embedding `ofFinite` (trivial infinite component) is compact and still
fixes $f$ on the left.

## Estimates from the rows, for arbitrary proper terms

The private lemma `estimatesOfRows` works with any `ProperTerms` $P$. It
assumes that $\theta$ preserves the canonical subgroup and that the split
lift acts trivially on every induced representation $P.\rho_P\,l$. For
the test $f$ it takes
the level $C$ from `compactFixer`. The row hypothesis at $C$ gives
counted bases (`EllipticRows`) for the main spaces `mainSpace` and for
the selected spans of the induced representations. Then
`EllipticRows.traceNormEstimate` is applied twice:

- to the main action `B.action` with the twist `B.U`; its compressed
  operators are by definition `mainOp`;
- for every regular class $i$ over a proper Levi $l$, to the induced
  representation $P.\rho_P\,l$ with the twist `P.twistOp i` (transfer
  followed by intertwining); its compressed operators are by definition
  the components `(piDisc …).proper i`.

The norm and measurability hypotheses come from `B.norm_action`,
`B.orbit`, `P.norm_ρP` and `P.aestronglyMeasurable`. Triviality of the
lift on the main representation comes from `B.action_lift` and the
preservation of the canonical subgroup by $\theta$.

## The realized proper family

The private lemma `compressionBounds` specializes this to the realized
terms $P=$ `R.terms h s.val L V` and a restricted tensor $f$. The proof
checks three things:

- The group scheme automorphism in `ProperFamily.geometric` maps the
  canonical subgroup into itself (`map_mem_canonicalSubgroup`), so
  $\theta$ preserves it.
- The lift of a height lies in the canonical subgroup (`B.lift_mem`) and
  is fixed by $\theta$ (`B.theta_lift`), so `Datum.fixed` gives
  $\xi(\text{lift})=1$. The second part of `InducedSliceStatement`
  (`SliceInputs.induced`) for the inducing parabolic `R.P l`, applied to
  the realized action `R.source h l`, then makes the lift act trivially
  on every induced space.
- The restricted slice input `SliceInputs.regular` shows that a
  restricted tensor is an adelic test function.

`estimatesOfRows` then gives the trace-norm estimates for `mainOp` and
for every proper component of `piDisc`. The hypothesis
`HasEllipticSelection R h labels s L V` supplies its row hypothesis.

## Assembling the statement

For each test $f_t$, `compressionBounds` gives both estimates for every
proof of integrability of $f_t$. These are the two estimate hypotheses
of `ProperSliceSeparationStatement`, applied to the same family, labels
`label '' pairs`, distinguished label $s$, level and tests. It returns
the following parts of the conclusion:

- the identity of the canonical label when $\xi=1$;
- the `Realizes` and `Standard` properties of the constructed operators;
- integrability of the tests and of their restrictions to height zero;
- `IntegrableTraces` at $s$;
- the `DiscreteTermSeparation` for all operators $T$, $W$ with these
  properties.

The remaining conjunct is the fixed-radius sum. For each $t$,
`labelTraceBound_of_traceNorm` turns the same two estimates into
`LabelTraceBound` for the image labels. Both of its trace-norm inputs are
`SliceInputs.norms`, since all the Hilbert spaces here lie in universe
`0`. The second part of `FixedRadiusStatement`, at the level $K$, its
match with `CanonicalSelectedTrace.outside`, and the set of pairs, then
gives the result. For every radius function and value $b$, the
zero-height coefficients indexed by the pairs of radius $b$ are
absolutely summable with sum `atRadius`.

`estimatesOfRows`, `compressionBounds` and `ellipticSeparation` set
finite heartbeat limits (at most 2,200,000) for elaboration of the large
dependent types.
