# Laumon's numerical statement over Laurent-series fields

The module `Langlands.Correspondence.HenniartLaumonNumericalProof` proves
`Langlands.Henniart.LaumonNumericalStatement` (module
`Langlands.Correspondence.HenniartLaumonNumericalStatement`) as `Langlands.Henniart.laumonNumerical`,
at all universes `u v` of the statement. The statement is the numerical consequence of Laumon's
theorem used by Henniart (1988), §4.3, printed p. 510: over the Laurent-series field `X = k((t))`
of a finite field `k`, for `s ≥ 1` and every torsion number `f` dividing `gcd (d + 1, s)`, the
refined Weil strata `W_X(d + 1, s, f)` and `W_X(d + s + 1, s, f)` (unramified-twist orbits of
irreducible Weil classes of the given rank, Swan exponent `s` and torsion number `f`) have the
same extended cardinality.

## Proof

The theorem is the implication `laumonNumerical_of_ladicTwistBijection`
(`Langlands.Correspondence.HenniartLaumonDeligneFromFourier`), which derives the statement from
`LaumonLadicTwistBijectionStatement` by transporting the twist-equivariant bijection of ℓ-adic
classes to an equivalence of refined Weil strata, applied to `laumonLadicTwistBijection`
(`Langlands.Correspondence.HenniartLadicTwistBijectionProof`).

`#print axioms laumonNumerical` reports `propext`, `Classical.choice` and `Quot.sound`.
