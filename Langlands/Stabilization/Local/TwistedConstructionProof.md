# One linear lift for every admitted spectral family

`Twisted.twistedConstruction` proves `TwistedConstructionStatement`.
The key to uniformity is to choose a linear lift from the geometric
realization and then use the spectral assertion about its **class**.

## Geometric realization

The proof extends `GermComparison` to `LocalData` using
`LeviPerturbation.dense_common` for density and the finite-dimensionality
clause of `TwistedDimensionStatement` at each Levi parameter. The helper
`exterior_laws` combines the assumed twisted link statement with source
stability, both link expansions, the weighted difference and compact
class results, and the ordinary and transfer support theorems.
`TwistedExteriorStatement` then gives `Epsilon.Away` with comparison map
`S.ordinaryTheta - S.endoscopicTheta`.

With the support, patching and evaluation hypotheses, the germ and
quotient results, and the separation hypothesis in the special case,
`TwistedMapStatement` gives the domain equivalence with `Admissible`,
the realization `rep` and the geometric pairing. For a geometric Levi
distribution $\delta$, only finitely many functionals $\delta\circ c_a$
are nonzero, where $c_a$ extracts the class at height $a$. Thus

$$
 \sum_a (\delta\circ c_a)(\epsilon(f))
 = I^{\mathcal E}(\delta,f)-I(\delta,f).
$$

The last clause of `rep` now supplies one complex-linear map $u$ on the
whole test subspace. Its almost compact value $u(f)$ represents
$\epsilon(f)$ and is bi-invariant under a compact open subgroup that may
depend on $f$.

## Keeping the lift under changes of height

For each allowed Levi torus realization, `TwistedSchwartzStatement`
identifies the height group with the projected logarithm image and gives
existence of a compatible height change. Take any such change $T$. If
both transported theta classes have `HasSpectrum` for the specified
coroots and family $\pi$, the class conclusion of `SpectralConclusion`
gives `HasSpectrum` for $T.\mathrm{classes}(\epsilon(f))$ on the complex
span of $\pi$.

By `T.classOf` this is the class of $T.\mathrm{test}(u(f))$. The field
`T.val` preserves its underlying function and hence the same compact open
bi-invariance. `T.eval` and the first clause of `rep` give the required
common regular orbital values.

Finally `spectrum_lift` uses `Schwartz.orbitalClassCoefficient` to identify
the height coefficients of a representative for each pulled-back linear
form with those of its class. This transfers rapid decrease. The Fourier
series have identical coefficients, so the same coroot-rational functions
witness the spectral identities on the imaginary torus. This step works
for the previously chosen $u$ and uses only the two theta estimates for
the family at hand.
