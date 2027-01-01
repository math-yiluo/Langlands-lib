# The first projection at a split unitary place

`Langlands.Global.UnitaryMatrixModel.SplitLocalizationStatement` states
the split-place comparison for the signed group scheme of
`UnitaryMatrixModel`. It applies at finite and infinite places.

Let \(L/K\) be number fields with a basis \(\beta\) of \(L/K\) indexed
by `Fin 2` and a nonidentity \(K\)-automorphism \(\sigma\) of \(L\).
At a place \(i\) of \(K\) choose a field \(F\) with a topological ring
isomorphism \(e_F:F\to K_i\). A ring homomorphism \(j:L\to F\)
extending `baseMap i eF` singles out the first factor of the split
quadratic algebra. For every such choice the statement asserts that
`SplitComparison β σ i eF j` is inhabited.

## Coordinates and subgroups

The comparison remembers the restriction of \(j\) to \(K\). Its
`points d` is a continuous group isomorphism with continuous inverse
from \(\mathrm{GL}_d(F)\) to the \(K_i\)-points of `groupScheme β σ d`.
For the image of \(g\), let \(M\) be the matrix obtained by
`HermitianIsometry.affinePointsEquiv`. For every \(r,s\) and each
basis index \(b\), `projection` requires
\[
\sum_a j(\beta_a)\, e_F^{-1}(M_{(r,a),(s,b)})
  = g_{rs}\,j(\beta_b).
\]
Thus the first projection of the image is \(g\), with no change of
basis on \(F^d\).

For either parity `b`, rank `n`, and cuts `c`, use the block shape
of `SplitBC.cutLabel b c`. Membership in its general linear parabolic,
Levi and unipotent radical is equivalent to membership of the image
in the respective ranges on points of the three standard scheme maps
to the whole group. This refers to flags from the global unitary group.
A split localization can have additional parabolics.

## Derivation from the split unitary model

Mok, *Endoscopic classification of representations of quasi-split
unitary groups*, arXiv:1206.0882v5, Notation, pp. 5–6, selects a place
above a split place and gives the two projection isomorphisms, related
by conjugated inverse transpose. His group on p. 5 uses the unsigned
antidiagonal. Here the matrix of the form is the signed antidiagonal
\(J=\Phi_d\) of (1.0.2) on p. 6, as in `UnitaryMatrixModel`. The
following computation gives the precise version used in the statement.

After scalar extension to \(F\), the two rows
\((j(\beta_a))_a\) and \((j(\sigma\beta_a))_a\) form an invertible
matrix. Indeed the two embeddings are distinct and independent,
as one sees by evaluating on \(1\) and an element moved by \(\sigma\).
In these coordinates the two basis scalars span the full diagonal
algebra on the two factors. Commutation forces a pair of matrices
\((g,h)\). The trace form becomes the sum of the two cross pairings
with matrix \(J\), since conjugation interchanges the factors.
Preservation means \(g^tJh=J\) and \(h^tJg=J\). For \(d>0\) the
two equations are equivalent by \(J^t=(-1)^{d-1}J\), and
\[
h=J^{-1}(g^{-1})^tJ.
\]
This gives the inverse to the first projection and the displayed
column equation. Both directions are continuous by matrix operations
on the matrix and its inverse, the fixed changes of basis, and
`HermitianIsometry.affinePointsHomeomorph`.

Block zero and identity conditions on the original two by two blocks
hold exactly when they hold in both factors. Each of the three
general linear subgroups is closed under inversion. Transposition
reverses block triangularity and conjugation by \(J\) reverses it
again by `SplitBC.cutLabel_isSelfDual`. Their composite preserves
block diagonality and identity diagonal blocks as well. Consequently
the condition on \(g\) suffices. The sign in `cutWeight` translates
these upper block tests into the scheme convention. With empty cuts
the parabolic and Levi are the whole group and the radical is trivial.
In dimension zero all groups are trivial. The module states the
comparison and supplies no Lean proof of its existence.
