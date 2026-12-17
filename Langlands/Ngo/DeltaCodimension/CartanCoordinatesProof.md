# The split toral quotient in dual lattice coordinates

`cartanCoordinates` proves `CartanCoordinatesStatement` using the
Jacobian identity `Langlands.Ngo.toralJacobian`. This is the coordinate comparison for the root
valuation calculation in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §5.7, as formulated in `Langlands.Ngo.DeltaCodimension.Cartan`.

Write $e_j=1\otimes B_j$ for the extended character basis and $T_j$ for
its dual basis of the Lie algebra. For a character $x$,
`toralLinear_coordinates` expands $1\otimes x$ in the $e_j$ and applies
the inclusion into the symmetric algebra followed by `toralCoordinates`.
The resulting polynomial is
\[
  \sum_j T_j(1\otimes x) X_j .
\]

For `lieAction_pullback` compare two algebra homomorphisms out of the
symmetric algebra. It suffices to compare their linear restrictions on
$e_j$. Pullback by $w$ substitutes for $X_j$ the linear polynomial with
coefficient of $X_a$ equal to
\[
  (w T_a)(e_j) = T_a(1\otimes w^{-1}B_j).
\]
The expansion above identifies this with the polynomial for $w^{-1}B_j$.
Thus the substitution on polynomials realizes the action of $w^{-1}$ on
functions. Applying it to each generator gives the invariance clause by
membership in `toralInvariants`. This argument works over finite fields
because it compares polynomials directly.

`rootDiscriminant_coordinates` uses `rootDiscriminant_val` and multiplicativity
to apply the same expansion to every root. Evaluation at $1\otimes\alpha_i$
is `rootForm k P i`, so the product includes both signs of each opposite
pair. Finally `ToralGenerators.jacobian` and the determinant of
`AffineJet.jacobian` both use the matrix with entry $\partial_j F_i$ in
row $i$, column $j$. Rewriting the discriminant in the toral Jacobian
identity therefore gives the last clause with the same unit $c$.
