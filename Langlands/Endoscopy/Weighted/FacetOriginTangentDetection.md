# Detecting small tangent vectors at the origin

`Langlands.Endoscopy.Weighted.Facet.OriginFibre.detects_tangent` gives a
divisibility criterion in the depth-zero split chart. Assume the Waldspurger
prime bound and the bound on the rank of the character lattice. Let \(X\) be
integral. Suppose that \([X,Y]\) has zero coordinate residues for every
integral \(Y\), and that every rational character of the group over the
separable closure has differential at \(X\) with zero residue. Then
\(X=dZ\) for some \(d\) in the maximal ideal of the separable closure's
valuation ring and some integral \(Z\).

This is an auxiliary argument for the origin fibre. It combines the chart
bracket relations, the cocenter comparison and the valuation ring property.

## Testing the root coordinates

Write the chart coordinates of \(X\) as a toral form \(v\) on the character
lattice and coefficients \(w_a\) of the root vectors \(e_a\). Write \(c_a\)
for the projection onto the coefficient of \(e_a\). The toral action in the
pinning transports through base change and conjugation to the chart. Thus
\(c_a([H,Y])=H(a)c_a(Y)\) for a toral vector \(H\).

For each root \(b\), apply this identity and Jacobi to the bracket of the
coroot vector \(H_b\) with \([e_b,e_a]\). Its \(a\)-coefficient equals both
\(H_b(a)c_a([e_b,e_a])\) and
\((2+H_b(a))c_a([e_b,e_a])\). The prime and rank bounds make \(2\) nonzero
when there is a root. It follows that \(c_a([X,e_a])=v(a)\). The other
test gives \(c_a([X,H_a])=-2w_a\). Both test vectors are integral, so
the residues of \(v(a)\) and \(w_a\) vanish, using nonvanishing of \(2\)
also in the residue field.

## Testing the toral form

The differential of a character is unchanged by the conjugation in the
chart, by naturality of the adjoint action and commutativity of the target.
Its value on each root vector vanishes because it preserves brackets,
the target Lie bracket is zero, and \([H_a,e_a]=2e_a\). On a toral
vector the defining formula for the tangent coordinates gives evaluation
on the restriction of the character. The residue form \(f\), transported
to the pinned torus lattice, therefore kills both roots and restrictions
of group characters.

The reflection formula implies \(f(w\chi)=f(\chi)\) for every Weyl group
element \(w\). For a weight \(\chi\), the sum \(s=\sum_w w\chi\) is fixed
by every reflection. Pairing the reflection formula with the corresponding
coroot shows over the integers that \(s\) annihilates all coroots. The
cocenter comparison applied to the identity inclusion and zero cocharacter
then extends \(s\) to a character of the group. Here the derived subgroup
and cocenter existence results supply the comparison data, and splitness
of the torus gives splitness of the cocenter. Hence
\(0=f(s)=|W|f(\chi)\). The chart's Weyl order divisibility and the prime
bound make this order nonzero in the residue field. This proves that
all the toral coordinate residues vanish.

## A single scalar

Evaluate the toral form on a finite integral basis and adjoin the finitely
many root coefficients. The resulting entries belong to the maximal ideal.
Total divisibility in a valuation ring gives a common divisor \(d\) in
that ideal by finite induction, starting with zero for the empty family.
Multiplication by \(d^{-1}\) gives integral entries, and multiplication
back by \(d\) recovers each original entry. If \(d=0\) all entries are
zero, so both assertions still hold. Integral linear combinations of the
basis give integrality on the entire lattice. Injectivity of the chart
coordinates now gives \(X=dZ\) with \(Z=d^{-1}X\).
