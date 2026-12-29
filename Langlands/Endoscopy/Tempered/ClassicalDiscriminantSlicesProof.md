# From classical centralizers to regular slices

`Langlands.Endoscopy.Tempered.classicalDiscriminantSlices` proves
`ClassicalDiscriminantSlicesStatement` by applying `discriminantSlices`
to the two matrix models. This is a local calculation for the orbital
comparison in [AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3),
pp. 188–189.

## Common matrix argument

Use the entrywise supremum norm. The ultrametric inequality gives the
submultiplicative estimate for matrix multiplication. The matrix space is
complete and totally disconnected. The group is also totally disconnected
by its continuous injection into this space. Restrict
the commutator to an endomorphism $d_x$ of the Lie algebra $Y$. Including
its range back into the matrices preserves the dimension, so the rank
formulas in ambient coordinates give exactly the required ranks.

Compose matrix trace with the specified scalar functional and multiply by
$c$. Cyclicity gives symmetry and turns left separation of the form into
right separation. The factor $c$ preserves separation because it is nonzero.
Square conjugacy at $s^{-1}$ gives the fixed-orbit condition at $s$. With
these facts, the invariant $\chi$ and the homogeneous equivariant family
$C$ supply the geometric hypotheses of `discriminantSlices`. In particular,
at each indicated nilpotent $x$, the strict derivative of $\chi$ is onto
and has kernel $\operatorname{im}d_x$. The family $C$ is injective at
$x$ and spans the Lie centralizers throughout a neighborhood of $x$.
Both $d$ and $C$ are chosen before the row and the measures.

For a nonempty row covering one invariant fiber, the proof passes the
given chart, measures, orbit distinctness and lattice hypotheses to
`discriminantSlices`. At a pair $(r,j)$ incident along the contracting
square ray it uses the assumptions that
$D_j=\det(d_{X_j}\bmod\ker d_{X_j})$ is nonzero, the self-dual mass
coefficient is one, and the weight equals $\Delta_r\sqrt{|D_j|_F}$
for the residue-normalized absolute value. This gives `RegularSlices`
with the prescribed $\Delta$.

## Even special orthogonal group

Use `evenPowerFrame` for the trace and Pfaffian invariants, their strict
derivatives and the centralizer coordinates. The Pfaffian column has
degree $m$ and the columns for $\operatorname{tr}(x^{2i+2})$ have
degrees $2i+1$ for $0\le i<m$. The sum of twice these degrees is
$2m(m+1)$. For nilpotent $x$, `evenRegularRank` converts
nonvanishing of the $2m$-th power into the rank $2m(m+1)$. The orbit and
trace results provide square conjugacy, commutator closure and separation.

## Unitary group

Nilpotence gives vanishing of the $(n+1)$-st power by the matrix size.
Nonvanishing of the $n$-th power then determines precisely the powers that
vanish. `unitaryRegularRank` gives rank $(n+1)n$. Use `unitaryPowerSlices`
for the coordinates of the twisted powers and the centralizer description
at such a point. Injectivity of the coordinate map gives linear independence
of its columns. The centralizer description puts every commuting vector in
their span.

Write $u_j$ for `unitaryPowerWeight` and represent the scalar twist by
the central matrix $U_j=u_j I$. Applying the coordinate map to the
$j$-th coordinate vector shows $U_j w^j\in Y$ for every $w\in Y$.
For the quadratic extension $E/F$, use the cyclic functional
$T=\tfrac12\operatorname{Tr}_{E/F}\circ\operatorname{tr}$.
The invariant and the columns of the frame are
$$
\chi_j(w)=T(U_j w^{j+1}),\qquad C_w(e_j)=U_j w^j.
$$
`tracePowerFrame` supplies the strict derivative, its kernel and
surjectivity, and a continuous frame spanning the nearby centralizers.
Conjugating powers and using cyclicity gives invariance of the traces
and equivariance of the frame. Scalar multiplication gives column degrees
$0,\ldots,n$ and preserves equality of invariant values. Summing twice
the degrees by induction gives $(n+1)n$, as required.
