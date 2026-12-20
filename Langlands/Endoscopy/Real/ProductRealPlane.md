# Induction in the two-dimensional real model

For any continuous complex character $\chi$ of $W_{\mathbf C}$,
`RealPlane.parameter` gives an archimedean `LRep` of degree two.
`RealPlane.gl` is the matrix of `Weil.Archimedean.twoDimensionalAction`
in the standard basis of $\mathbf C^2$. The latter action is the one
obtained by evaluating the induced functions at $1,j$ in
`Langlands.Weil.ArchimedeanRepresentation`.

In these coordinates the actions of $z\in\mathbf C^\times$ and $j$ are

$$
 \begin{pmatrix}\chi(z)&0\\0&\chi(\bar z)\end{pmatrix},\qquad
 \begin{pmatrix}0&1\\\chi(-1)&0\end{pmatrix}.
$$

## The parameter conditions

`gl_even` and `gl_odd` compute the entries on both components of the
Weil group from `twoDimensionalAction_apply`. Each component is clopen,
so evaluating on each basis vector gives continuous entries. Applying the
same argument after inversion gives continuity into the unit group.
The even elements act diagonally. For the odd elements the off-diagonal
entries $a,b$ are nonzero and the square is $ab$ times the identity.
The separable polynomial $X^2-ab$ therefore annihilates the action,
which gives semisimplicity. The Deligne map is constant at infinity.
These facts prove `RealPlane.isL`.

## Application to a CM plane

`CM.Realized.model` uses the local calculation of `ProductCMInfinity`
for the complex component of the given Hecke character. The two entries
on the diagonal are the normalized angular power of degree $2m(v)$ and
its inverse. The value on $-1$ is one, as required in this even weight.
By `Model.unique` the class of this induced representation is the only
one satisfying `Model .orthogonal (2 * m v)`.
