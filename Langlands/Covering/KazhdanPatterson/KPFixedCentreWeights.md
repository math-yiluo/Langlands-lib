# Weighted comparison for the orthogonal family of competitors

In the proof of the theorem of §28 of Flicker and Kazhdan, *Metaplectic
correspondence* (1986), p. 105, the choice of pseudo-coefficients at two
places restricts the summands in (20.1). `HasKPAuxiliaryTypeComparison`
records sufficient trace identities to make this selection while also
retaining the closed span required for uniqueness of the global subspace.
The identities themselves are hypotheses.

## Weighted traces

For each test index $t$ let $q(t)$ and $w(t,i)$ be its weights on the source
and on summand $i$. For **every** tuple of Schwartz–Bruhat functions on
the free set the comparison requires the summable identity

$$
\sum_i w(t,i)\prod_v\operatorname{tr}\pi_{i,v}(f_v)
= q(t)\prod_v\operatorname{tr}\tau_v(f_v).
$$

A distinguished test has nonzero source weight. Its nonzero spectral
weights equal the source weight and occur only on indices satisfying a
predicate $A$. Every index it misses must be detectable by a test with
zero source weight, nonnegative real parts of all spectral weights and
strictly positive real part at that index.
`HasKPAuxiliaryTypeComparison.of_indicators` verifies the weight conditions
for indicators of labels whenever the source label implies $A$.

## Detection of a lifting component

`KPTraceCoverData.productTrace_of_auxiliaryTypeComparison` takes the
[orthogonal family with finite components](KPFixedCentreComponents.md)
and a covered representation at the first auxiliary place $a$ lifting
to the given ordinary component. Here $A$ means that the summand's
component at $a$ is equivalent to that covered representation.
Transport of isotypicity across this equivalence supplies the required
lift at $a$. The conditions away from the free set and both auxiliary
places follow from membership in the family.

The closed span of the family contains every competitor by hypothesis.
Apply the [auxiliary selection theorem](KPFixedCentreSelection.md) to
all its indices. The positive tests at the free places rule out missed
indices, and dividing by the distinguished source weight gives the
normalized product trace for this free set. The conclusion imposes no
lifting condition at the second auxiliary place. Constructing auxiliary
tests and proving the weighted identity are separate analytic questions.
