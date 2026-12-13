# Integral scalar coordinates over a local field

Let $K$ be a nonarchimedean local field of characteristic zero and $T$ an
endomorphism of $K^r$ preserving the standard lattice. Suppose $T^m=1$ and
$m$ has valuation one in multiplicative notation. `IntegralTorsionCoordinates`
gives a $K$-linear isomorphism
$$e:K^r\longrightarrow\prod_i L_i^{d_i}$$
for finitely many finite extensions $L_i/K$ and positive $d_i$. It carries
$T$ to multiplication by a tuple $x$ with $x^m=1$ generating the product of
fields over $K$. Moreover $e$ carries the standard lattice exactly onto
$\prod_i O_{L_i}^{d_i}$ for the spectral extension valuations.

This is the integral change of coordinates for the finite-order operator in
the centralizer restriction of Kazhdan–Patterson, *Towards a generalized Shimura
correspondence* (1986), Theorem 5.2, p. 212.

## Proof

The minimal polynomial divides the separable polynomial $X^m-1$.
`squarefreeOperatorCoordinates` first supplies coordinates over the fields.
The tuple satisfies the same polynomial relations as $T$, in particular the
torsion relation. `transport_standard_lattice` describes the image of the
standard lattice as the range of a linear map over the base valuation ring,
with the transported standard basis showing that this image spans.

The spectral integer rings are the integral closures by
`spectralIntegers_isIntegralClosure` and are discrete valuation rings by
`finiteExtensionIntegers_isDiscreteValuationRing`. The agreement of the
base integer rings in `localNormedField_integer` identifies $m$ as a unit.
Thus `torsionProductLattice` applies to the transported lattice. Changing
bases separately in each factor gives the asserted integrality equivalence
and preserves the scalar action formula.
