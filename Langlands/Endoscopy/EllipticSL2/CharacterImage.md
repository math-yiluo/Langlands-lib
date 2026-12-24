# Prescribing character integrals of elliptic transfers

Let \(E=F(\sqrt d)\), with \(d\) nonsquare, and let \(T\) be the norm-one
torus of \(E/F\). The elliptic example in Kaletha's *Lectures on the Stable
Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75, motivates the
choice of torus. The interpolation results here are consequences of the
local transfer constructions and character orthogonality.

`HasCharacterIntegrals` prescribes one number \(c(\theta)\) for each continuous
character \(\theta:T\to\mathbb C^\times\). On the root cover one integrates the
genuine test function against `genuineCharacterEquiv` applied to \(\theta\).
On \(E^\times/F^\times\) one integrates the descended product of an auxiliary
test function with `auxiliaryDual` applied to \(\theta\), for **every**
continuous auxiliary character \(\rho:E^\times\to\mathbb C^\times\). Both
integrals must equal \(c(\theta)\). The measures are `rootCoverMeasure` and
`auxiliaryQuotientMeasure` formed from the same torus measure \(dt\).

For a continuous function \(g\) and its corresponding test functions,
`hasCharacterIntegrals_iff` reduces these requirements to
\[
  \int_T g(z)\theta(z)\,dt(z)=c(\theta).
\]
The forward implication uses the cover with its Borel measurable space.
The reverse implication applies both integral identities in `ComparisonIntegral`.
`realTransfer_hasCharacterIntegrals_iff` and `padicTransfer_hasCharacterIntegrals_iff`
specialize this reduction to the normalized transfers.

Fix Haar measures and a reference test function \(f_0\) on \(\mathrm{SL}_2(F)\).
The following results allow one to vary the group test function while preserving
the regular stable integrals of \(f_0\).

* For a p-adic field, `exists_padicTransfers_characterIntegrals_iff` treats
  finitely many nonsquare parameters in pairwise distinct square classes.
  A single test function realizes the prescribed integrals at every torus
  exactly when each family has finite support and satisfies
  \(c_i(\theta^{-1})=c_i(\theta)\). Indeed, `exists_even_characterIntegral_iff`
  characterizes the integrals of even locally constant functions on each
  compact torus. The simultaneous transfer theorem realizes the chosen
  functions together.
* Over the reals, `exists_realTransfer_characterIntegrals_iff` assumes finite
  support and proves that inversion symmetry is necessary and sufficient.
  Necessity follows from inversion invariance of transfer. For sufficiency
  form the finite sum of inverse characters with coefficients
  \(c(\theta)/dt(T)\). Each summand is smooth by `torusCharacter_smooth_iff`,
  so the sum belongs to `RealSheets.torusTests`. It is even and has the
  required character integrals. `exists_realTransfer_fixed_regular_iff`
  lifts this sum to a group test function.
