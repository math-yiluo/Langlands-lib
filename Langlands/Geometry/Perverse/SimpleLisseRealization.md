# Weil cohomology on a smooth affine stratum

`SimpleLisseRealizationStatement` compares irreducibility first in two
models of the coefficient category and then under Weil realization.
For any scheme, an irreducible locally free condensed module in the
sense of `IrreducibleLisse` gives an irreducible adic local system via
`adicSheafEquivCondensedMod`.

Let the scheme now be smooth of relative dimension $d$, irreducible,
affine, separated and of finite type over a finite field of characteristic
different from $\ell$. If a simple perverse sheaf has lisse ordinary
cohomology, the cohomology of its Weil realization vanishes outside
$-d$. In degree $-d$ it is irreducible among lisse Weil sheaves.
Irreducibility here includes the Frobenius structure.

This comparison combines the shifted local systems in the description of
simple perverse sheaves in Beilinson–Bernstein–Deligne, *Faisceaux pervers*,
§4.3, with the arithmetic local system argument of §5.3.4, printed p. 136.
It is a derived step for using `LisseHeartStatement` and
`LisseRealizationStatement` with the canonical realization of complexes.
