# Which elliptic transfers detect all regular orbital integrals?

Let $F$ be the real field or a p-adic field and $d_i$ a family of nonsquares.
`CoversEllipticClasses d` means that for every nonsquare $e$ there is an $i$
with $ed_i$ square. This allows repetitions. Its negation is equivalent to the
existence of a nonsquare satisfying `OmitsSquareClass d`.

Fix a Haar measure on $\mathrm{SL}_2(F)$ and, for each index, a Haar measure on
the norm-one torus, a nontrivial additive character and a pinning parameter.
Fix **any** group test $f_0$. Consider all tests $f$ having

* the same regular stable integrals as $f_0$, including the split integrals, and
* the same integrals of their transfers against every continuous character at
  every listed torus as those of $f_0$.

Every such $f$ has the same rational regular semisimple orbital integrals as
$f_0$ if and only if `CoversEllipticClasses d` holds. `realOrbitDetection_iff`
uses smooth compactly supported tests and `padicOrbitDetection_iff` uses
Schwartz–Bruhat tests. The criterion includes empty families. Over the reals a
single elliptic torus already gives coverage since all nonsquares are negative.

## Proof

Coverage implies detection by `sameRegularOrbits_iff_real` or
`sameRegularOrbits_iff_padic` in `OrbitSeparation`.

Conversely, suppose a nonsquare class $e$ is omitted. Give its torus a Haar
measure and choose transfer parameters. In the p-adic case
`padicUnitaryAdditiveCharacterExists` supplies an additive character even when
there are no listed indices. Write $h$ for the transfer of $f_0$ there. On this
compact torus the constant function $h(1)+1$ is an inversion-invariant test.
By `OmittedClass` we may prescribe it as the transfer of $f$ while preserving the
regular stable integrals and the entire transfer of $f_0$ at every listed index.

If the indicated data detected the regular orbital integrals, then $f$ and
$f_0$ would have equal regular orbital integrals. The lemmas
`SameRegularOrbits.realTransfer_eq` and `SameRegularOrbits.padicTransfer_eq`
then give equal transfers on the omitted torus as well. They use equality of
character integrals from `SameRegularOrbits.coefficients` and uniqueness of
continuous functions from those integrals. Evaluation at the identity would give
$h(1)+1=h(1)$, a contradiction.

This criterion is derived from the simultaneous image and separation results
for the elliptic model of Kaletha, *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, Example 3.37, pp. 74–75.
