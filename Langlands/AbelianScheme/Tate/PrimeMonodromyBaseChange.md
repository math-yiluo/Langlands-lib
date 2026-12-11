# Base change of rational prime Tate monodromy

For \(b:S'\to S\), an abelian scheme \(A\) over \(S\), and a field-valued
point \(t\) of \(S'\), `PrimeAdic.rationalBaseChangeMonodromyIntertwiner`
identifies the rational prime Tate module of \(b^*A\) at \(t\) with
that of \(A\) at \(b\circ t\), for a prime invertible on both bases.
The fundamental group at \(t\) acts on the latter module through its
map to the fundamental group at \(b\circ t\).

The equivalence is `PrimeAdic.rationalBaseChange`, and its equivariance
is `PrimeAdic.rationalBaseChange_monodromy` from
`Langlands.AbelianScheme.StrictHenselianEchelonTwoInertiaReduction`.

`fundamentalGroupMap_pointPrecompositionAut` follows by pulling back
a finite étale cover and computing the action of the pushed loop on
each lift. The two projections show that the loop downstairs
precomposes by the same automorphism of the field point.
`PrimeAdic.rationalBaseChange_pointPrecomposition` applies the
equivariance to every integer power of these loops.
