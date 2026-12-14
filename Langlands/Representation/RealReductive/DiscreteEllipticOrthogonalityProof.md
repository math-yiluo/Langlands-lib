# Discrete series and the elliptic moment

`discreteEllipticOrthogonality` proves `DiscreteEllipticOrthogonalityStatement`.
For a connected group with ${}^0G=G$, choose a compact Cartan subgroup and
normalize its Haar measure to have mass one. For irreducible discrete series
$\pi,\sigma$ and any nonzero $K$-finite vector $x$ of $\pi$, the elliptic
moment of $g\mapsto\langle x,\pi(g^{-1})x\rangle$ against a regular character
function of $\sigma$ detects whether $\pi$ and $\sigma$ are equivalent.

This combines Schur orthogonality and elliptic integration as in Wallach,
*Real Reductive Groups I* (1988), §§1.3.3, 8.6.4 and 8.7.3–4, printed
pp. 23–24 and 322–325. The proof applies `discreteEllipticOrthogonalityReduction`.
`discreteCoefficientCuspidality` makes the inverse coefficient a cusp form.
For each Borel structure on ${}^0G$, `InnerOrbital.temperedCharacterWeightIntegrable_of_denseInner`
provides the integrability estimate used to identify the global character
pairing with the elliptic moment divided by the Weyl group order. The
reduction proves nonvanishing of that pairing exactly for equivalent
representations, without fixing a formal degree.

## The group hypothesis in the weight estimate

The proof uses topological connectedness before applying the reduction.
It gives inner type by `isInnerType_of_connectedSpace`, and the image
of the group is connected. Thus its identity component is Zariski dense
in the image, as required by `InnerOrbital.of_connected`. The image need
not exhaust the real points of the algebraic hull.

The local tactic `replay_character_weight` uses the proof transformation
of [InnerOrbitalExtension](InnerOrbitalExtension.md) on
`temperedCharacterWeightIntegrable_of_connectedRealPoints` from
[ConnectedCharacterWeight](ConnectedCharacterWeight.md). It replaces
`IsConnectedRealPoints` by `InnerOrbital.DenseInner` throughout the affected
proof terms. The corresponding lemmas give inner type, propagation of
polynomial vanishing from a component, and preservation of the hypothesis
under passage to a Levi. Lean checks the transformed declarations and the
resulting weight estimate.

In this argument the basic inequality bounds the character times the
square root of the absolute Weyl discriminant by a polynomial in Cartan
length. Regularity of invariant integrals bounds normalized spherical
orbital integrals, and the finite Cartan cover gives one decay exponent
for the group integral. See Wallach, *Real Reductive Groups I* (1988),
§§7.4.6, 7.4.8–10, 8.6.1 and 8.6.3, printed pp. 247–250 and 320–322.
