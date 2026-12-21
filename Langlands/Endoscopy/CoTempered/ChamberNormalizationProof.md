# Proof of chamber normalization

`MainDiagram.chamberNormalization` applies to the two multipliers in
Step 3 of the proof of Theorem 6.5.1 of AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, pp. 115–116, with the normalization of §1.7.

For a Weil–Deligne pair the modified gamma factor is
$\epsilon(s)L(1+s)/L(s)$. The spectral analyticity theorem and the
analytic correction for the monodromy quotient give an analytic epsilon
factor with values in the units. Both shifted $L$-factors are meromorphic
of finite order at every point, hence nonzero on a punctured neighborhood.
Multiplication and division give the same two properties for the modified
gamma factor. Apply this argument first to the induced mixed pair, whose
weight is one, and then to the Artin pair of the pure grade composed with
$s\mapsto 2s$. Doubling carries punctured neighborhoods into punctured
neighborhoods. The Weyl lambda factor is a unit, so the conclusion holds
for each of the two complete multipliers.

At a point where both multipliers are nonzero the cancellation identities
for scalar multiplication give the two required equations. Apply the inverse
scalars to any other solution, and use extensionality of intertwining maps
on sections to obtain uniqueness. To verify `Charts.RawRegular`, move the
inverse scalar through the inclusion when necessary, then through the chart
and linear functional. Each resulting coefficient is a product of two
meromorphic functions. Both inverse multipliers are continuous on a common
punctured neighborhood of zero by meromorphy. Intersect this with the
neighborhood for the original coefficients. The intersection works
simultaneously for all sections and linear functionals.
