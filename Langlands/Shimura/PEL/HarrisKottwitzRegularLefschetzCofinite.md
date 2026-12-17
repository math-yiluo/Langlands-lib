# The regular geometric side outside finitely many primes

`cmHarrisKottwitzRegularSupportLefschetzGeometricSide`
proves the geometric-side formula for Hecke elements of regular support.
It applies `frobeniusCorrespondenceLefschetz` at the universes of the
special-fibre correspondence, evaluates the weighted fixed-point sum with
`harrisKottwitzRegularPointCount` and compares the geometric summands using
`regularCountTestComparison`. The proof packages the tower hypotheses with
`dualAbelianBaseChange` and applies `integralModelAlmostAllPrimes`. Proof
irrelevance identifies the supplied finite étale torsion witness with the
one used in the fixed-chart theorem.

The proof fixes a place witnessing smallness of the level. It excludes the
rational prime of that place, the auxiliary regular-support prime, and the
three finite exceptional sets for the localized Harris order, the local
components of the Hecke representatives, and the integral model. At each
remaining chart the order localization gives hyperspecial data compatible with
the chosen splitting. The integral model supplies representability, finite
étale level maps and properness in the division case. The away adelic comparison
and the generic-fibre comparison identify the tower used in the fixed-chart
theorem. That theorem constructs the normalized Haar measure and gives
Kottwitz's geometric side with geometric Frobenius at the specified place.

The geometric identity is Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties*, Invent. Math. 108 (1992), equations
(5.1)–(5.2) and Lemma 4.1, pp. 660–663. The prime-local integral model and its
level maps use the PEL moduli problem in Kottwitz, *Points on some Shimura
varieties over finite fields*, J. Amer. Math. Soc. 5 (1992), §§5–6,
pp. 389–393.
