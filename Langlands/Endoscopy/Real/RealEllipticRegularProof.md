# Abelian centralizers in signed elliptic charts

`Langlands.Endoscopy.Real.realEllipticRegular` proves
[`RealEllipticRegularStatement`](RealEllipticRegularStatement.md). Write
\(T=E.\mathrm{twisted}(a)\) and \(R(b)=E.\mathrm{rotate}(b)\). The centralizer
under consideration is the entire subgroup of complex special orthogonal
isometries commuting with \(T\). The argument allows every nonzero value
\(a_*=a(\mathrm{none})\) on the last plane.

## Simple spectrum determines the centralizer

In `diagonal_action` the change of coordinates is `E.coord` followed by
`eigenBasis a`. Write \(\lambda_j\) for `eigenvalues a j`. Applying
`twisted_eigenvalues` to a single coordinate vector and to its image under a
commuting isometry gives \(\lambda_j F_{ij}=\lambda_i F_{ij}\) for the matrix
\(F\) in these coordinates. Injectivity of the eigenvalue function kills every
off-diagonal entry. Conjugation preserves the determinant, so the diagonal
multipliers have product one.

`diagonal_constraints` uses preservation of the self-pairing under `cross`.
On an initial pair, the vector supported there with coordinates \((1,1)\)
has self-pairing \(2\). Its image has self-pairing twice the product of the
two multipliers, so this product is one. Cancelling all such products in the
determinant gives \(c_+c_-=1\) on the two final eigenlines. The unit coordinate
vector on the \(+1\) line has isotropic coordinates
\((1/2,a_*^{-1}/2)\) and nonzero self-pairing \(a_*^{-1}/2\).
Hence \(c_+^2=1\), giving \(c_+=c_-\).

`fixed_of_simple` assembles the paired multipliers into units \(b_i\) with
specified inverses. On the last plane the common sign acts by a scalar in
either basis. Thus the isometry is \(R(b)\). The equivalence `rotate_commute`
shows that \(\theta b=b\) and gives the converse inclusion.

## An abelian centralizer forces simple spectrum

`signed_permutation` constructs an orthogonal isometry \(k\) by pulling back
pairs along a permutation \(p\) fixing the last index and optionally exchanging
the axes of each pair. Reindexing the sum for `cross` proves invariance, since
a flip just interchanges the two summands on its plane. This isometry commutes
with the last-plane mirror. It commutes with \(R(b)\) exactly when
\(b_i=b_{p(i)}\) on unflipped pairs and \(b_i=b_{p(i)}^{-1}\) on flipped pairs.
Necessity follows by testing on the vector with all pairs \((1,1)\), and
sufficiency follows coordinate by coordinate.

Suppose the special centralizer is abelian and \(kT=Tk\). Then \(k\) commutes
with every fixed rotation. Indeed, the rotation is special by `rotate_special`.
If \(k\) has determinant \(-1\), so does \(T\) by `det_twisted`, and \(kT\)
belongs to the special centralizer. Commuting \(kT\) with the rotation and
cancelling \(T\) proves the claim in `commute_of_abelian`.

For initial indices \(i,j\), `separate` uses the transposition of these indices
when \(a_i=a_j\), adding flips at both indices when \(a_i=a_j^{-1}\). For
\(i=j\) the latter operation is a single flip. In each case \(k\) commutes
with both factors of \(T\). Take \(b_i=2\) and every other parameter equal to
one. This fixed rotation detects a move of \(i\) since \(2\ne1\), and a flip
at a stationary \(i\) since \(2\ne2^{-1}\). Thus equality requires \(i=j\),
and reciprocal equality is impossible. In particular no initial parameter
can be \(1\) or \(-1\). `simple_of_abelian` now separates all axes, including
the two last eigenvalues \(1,-1\). The argument also covers \(m=0\), where
there are no initial pairs.

## Source and scope

This matrix calculation is derived from the signed plane model for the even
orthogonal outer coset of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, Appendix E.1, pp. 195–197. It isolates the abelian
fixed-group condition in Kaletha, arXiv:2210.02519v2, §3.3, p. 12, relevant
to the strongly regular elliptic setting of Kaletha–Mezo,
arXiv:2605.06922v1, §6.9, p. 69, (6.9.1). It concerns the centralizer of
the element in the given chart. Existence of a stable Borel pair and the
character identity are separate questions.
