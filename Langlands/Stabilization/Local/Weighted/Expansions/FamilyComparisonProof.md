# Comparison on the span of transferred fibres

`familyComparison` proves [FamilyComparisonStatement](FamilyComparison.md),
the conditional passage from regular support to geometric distributions in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.7.4(i)–(ii) and III.7.5(i)–(ii), printed pp. 401–405. The two cases
share the same linearity argument. They differ in the allowed generators
and the source of the regular comparison.

## Normalization

Write $I^E$ for the descended endoscopic integral and $I$ for the invariant
integral. We use the transfer maps and Haar coordinates of the comparison
inputs. The measured identities pair a distribution carrying the dual Levi
Haar line with an invariant test carrying the ambient Haar line. The test
is the same $f$ on both sides, as in II.1.16(i)–(ii), p. 259, including
where the right side on pp. 401, 402 and 405 prints $a$ in the test position.
For the individual endoscopic sum the elliptic weight is the Levi centre
index divided by the ambient centre index, or the reciprocal kernel order
in II.1.12(1)–(2), pp. 229–230. The matched weights in the restriction
argument use this same convention.

## From generators to all individual inputs

`SpanningExpansions.compare` takes $K=\ker(I^E-I)$ in the distribution
space of the Levi. Thus $v\in K$ means equality of the two ambient
distributions at $v$. By `equisingularComparisonLaws`, the equisingular
expansions and comparison on strongly ambient-regular support give
measured agreement over each equisingular class. The coordinate criterion
in `sourceStabilityLaws` puts each such subspace in $K$, hence also their
sum `equisingularSupport`.

For a Levi datum $i$, let $T_i$ be the transpose of its test transfer and
let $D_{i,c}$ be the stable geometric subspace over the semisimple parameter
$c$. The two linear reductions on p. 404 take the form

$$
  \operatorname{sourceGeom}(M)=\sum_i\sum_c T_i(D_{i,c})
$$

by `transferFibresLaws`. For each summand `SpanningExpansions` bounds
its image by the sum of `equisingularSupport` and the span of the allowed
$T_i(\delta_V)$ from expansions $V$. By `fibreComparison` each such
transfer has a supported lift with a `CentralPair`. Applied to this pair,
`centralComparisonLaws` uses induction for the intermediate Levi terms
and comparison on generic equisingular translates. Separating the greatest
logarithmic class from the constant as in III.7.4(3)–(4), p. 404, gives
$I^E(T_i\delta_V)=I(T_i\delta_V)$. This places the generator in $K$.

Consequently $K$ contains the entire geometric subspace. Returning to
measured agreement gives `EndoscopicWeightedIdentity C`. The equivalence
in `transferFibresLaws` now gives `C.onFibres D`, namely equality of the
individual integral at $\delta$ with $I(T_i\delta)$ for **every**
$\delta\in D_{i,c}$. This includes zero transfers and inputs without an
expansion of their own.

## Coefficients and systems

For III.7.4 the spanning hypothesis allows exceptional parameters.
Separately, `fibreComparison` with induction, equisingular expansions and
regular comparison gives `V.Compares` for each supplied expansion. This
compares the logarithmic tensors for every lattice class, including the
greatest, in the original coordinates with the distribution factor taken
modulo the annihilator of the common constant term.

For III.7.5 the nonexceptional clause of `fibreComparison` gives the class
comparison at each system $B$ for every expansion without exceptional
parameters. This conclusion requires no regular identity. For the integral
comparison the spanning hypothesis uses only such expansions.
`specialize_hypotheses` restricts both induction clauses, at earlier
triplets and at strictly larger Levi spaces, to `SystemDomain.rows P`.
Each selected row comes from a family satisfying $P$, so its identity is
the family assertion evaluated at the specified system.

At each $B$, `regularRestriction` applies III.2.9, pp. 341–343, to the
supplied `HasRegularModel`, which includes the untwisted regular identity.
The kernel argument then gives both the individual comparisons and the
measured identity at $B$. Taking these conclusions for all $B$ gives the
two family conclusions. The construction of the models and expansions,
their spanning properties and the local induction hypotheses remain inputs.
