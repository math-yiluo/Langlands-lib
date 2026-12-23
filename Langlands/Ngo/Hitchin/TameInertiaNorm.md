# Smooth neutral norm presentations with tame inertia

Let \(Z\to X\) be a finite flat morphism locally of finite presentation
over a field \(k\). A finite group \(G\) acts on \(Z\) over \(X\). Suppose
there is an integer \(n\) invertible in \(k\) such that \(g^n=1\) whenever
\(g\) fixes a geometric point of \(Z\).

Let \(J\) be the smooth affine restriction of units with geometrically
connected fibres. A basis of a finite free integral \(G\)-module gives
coordinates on a power \(K\) of \(J\). Use `UnitRestriction.inducedAction`
to combine the deck action and the action on the lattice. Write \(F\)
for the fixed group and \(N:K\to F\) for the norm.

`TameInertiaNormStatement` asserts existence of `PowerCoordinates.NeutralNorm`
for this action. The norm factors through the neutral open of \(F\)
and the sum of the differences on the product indexed by \(G\) factors
through the neutral open of \(\ker N\). Both factorizations are smooth
quotients with the kernels specified in `NeutralNorm`. The full norm
kernel is smooth.

This is a geometric ingredient in the calculation of the neutral Picard
components in Ngô Bảo Châu,
[*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Proposition 4.10.3 (printed p. 72), used in Proposition 5.5.1 (p. 98).
On a component of the normalized split cameral cover take \(n\) to be
the Weyl group order, invertible by the characteristic hypothesis on
p. 8. A deck transformation fixing a geometric point also fixes its
image in the split cover. Its outer coordinate fixes the outer frame
there, hence is the identity. The component stabilizer as a whole can
contain outer translations. Its order need not be invertible.
