# The singular elliptic class of the unitary identity

`unitaryEllipticity` proves
[`UnitaryEllipticityStatement`](UnitaryEllipticity.md). It computes the
parameter of the rational identity of $SU(3,1)$ in the given chart for
any transporter with matrix $g(C.a)$ and any positive readout satisfying
`Diagonal.realizes`. The calculation uses the supplied pair and chamber
comparisons. Its cocharacter conclusions apply to every realization in
`Diagonal.inFixedCoordinates`. Existence of such a realization is the
separate assertion `UnitaryCocharactersStatement`.

## The chamber and the active roots

Let $q$ denote the pair obtained from the readout by `Comparison.pair`.
By `Comparison.mu` and the readout, its torus coordinate $m$ is the point
with products $(-1,1)$. The translated identity $C.q\,x$ represents $m$
by [`unitaryFrame`](UnitaryFrameProof.md). Thus `Model.central_iff`
identifies the subgroup $W_m$ in the parameter coordinates with the Weyl
group of the connected centralizer inside the ambient group $W$.
By [`unitaryWeyl`](UnitaryWeylProof.md), this is precisely the stabilizer
of $m$ in $W$. It consists of the independent inversions of the two
products. The subgroup identification preserves cardinality, so
$|W_m|=4$ and $|W|=8$ give properness.

`ChamberComparison.normalized` takes positivity of the input to
normalization of $q$. An element of `Chambers.fix q` fixes $m$ and
preserves the positive system there. Since it belongs to $W_m$, it and
the identity carry the same chamber to itself and differ by an element
of $W_m$. The uniqueness of chamber correction, in
[`Chambers.Carries.equal`](ChamberFibreProof.md), makes them equal.
The identity also intertwines the cocycle, so the fix set is exactly
$\{1\}$.

The same uniqueness detects singularity. By `ChamberComparison.induced`,
every root in the positive system at $m$ is active. If no root were
active, this positive system would be empty. Every element of $W_m$
would then preserve it and hence equal the identity, contradicting
$|W_m|=4$. This argument needs only the activity implication of the
induced chamber condition.

## Exclusion of central origins

For an origin $e$, take a lift $z$ to the geometric centre in the torus.
By `Model.present_mk`, the point presented by $(1,e)$ is the conorm of
$z$. Every Weyl representative commutes with the inclusion of $z$.
Injectivity of the torus inclusion and the conorm equation in
`EndoscopicTorus.Carries` therefore show that every element of $W$ fixes
this point.

If the class of $q$ belonged to `centralClasses`, it would have a
representative with such a torus point. By
[`Pair.classOf_eq_iff`](ChamberParametersProof.md), a Weyl element takes
that point to $m$. Hence the points coincide, making all of $W$ fix $m$,
contrary to properness of $W_m$. This excludes the whole class even
without using Galois fixedness of the proposed central origin.

## Inversion and both fixed centres

Simultaneous inversion belongs to $W_m$ by the two-sign description.
Write $w$ for this element and $e_Y:\mathbb Q^2\simeq Y$ for the given
cocharacter coordinates. If $w$ takes $e_Y(i,j)$ to $e_Y(r,s)$ for
integer coordinates, compatibility with `powers` gives

\[
  (z^{r+s},z^{r-s})=(z^{-(i+j)},z^{-(i-j)})
  \qquad (z\in\overline{\mathbb Q}^{\times}).
\]

Evaluation at $2$ determines both exponents, since the embedding of
$\mathbb Q$ into its algebraic closure is injective and integer powers
of $2$ are distinct in $\mathbb Q$. Thus $r=-i$ and $s=-j$. Applying
this to the two basis vectors and using linearity gives $w=-1$ on $Y$.

A vector fixed by $w$ satisfies $2y=0$, hence vanishes. This gives
`L.ambient = {0}` since the ambient fixed space requires invariance
under all of $W$. For any pair $p$ in the class of $q$, the class
criterion gives $u\in W$ taking $m$ to the torus point of $p$.
`Coordinates.conjugate` puts $uwu^{-1}$ in the connected centralizer
Weyl group there. It still acts by negation, so `L.fixedCentre p` is
also $\{0\}$. Zero satisfies the Galois conditions in both definitions
by linearity. Taking $p=q$ gives the asserted fixed centre, and equality
with the ambient space for every $p$ proves `L.Elliptic q.classOf`.
