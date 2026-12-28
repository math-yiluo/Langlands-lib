# Local cap generators of Chevalley rank

`ChevalleyLocalGeneratorsStatement` concerns a proper family $Y\to S$ and
an action with affine stabilizers of a smooth separated commutative group
scheme $P\to S$ of relative dimension $d$, quasi-compact over $S$. The base
$S$ is separated of finite type over an algebraic closure $K$ of a finite
field, with $\ell$ different from the characteristic. Take a presentation
$W$ of $P\times_S Y$ with $W$ separated of finite type over $K$.
The projection and the action give two product squares. They define a
geometric automorphism $b$ of the pullback to $P$ of the relative compact
image $A$ of the constant object for $Y\to S$.

Take a $K$-point $r$ of $S$ with image $x$. Let $\delta$ be the affine
dimension of the geometric neutral group there and put $e=d-\delta$.
Require an ample line bundle on $Y_r$. Assume that on each abelian variety
of dimension $e$ over $K$, every ample line bundle admits a trivialization
of the coefficient twist for which its $e$-th cup power of the first Chern
class is nonzero.

Factor $r$ through $y\colon\operatorname{Spec}R\to S$ with $R$ strictly
henselian local, its spectrum topologically Noetherian and the closed point
mapping to $x$. Supply comparisons of the fibre functors from $x$ to the
closed point and from there to the field point along this factorization.
Require that $y$ be an open immersion or that it preserve the perverse
heart and simple boundary in the sense of `PreservesHeart` and
`PreservesSimpleBoundary`.

There is an abelian variety $B$ of dimension $e$ whose degree-one homology
$V$ has dimension $2e$. For every family of endomorphisms of $A$ whose
pullbacks commute with $b$, the total stalk at $x$ is finite dimensional
over the coefficients and free over $\bigwedge V$. The same action has a
product retract (`IsCapProduct`) and equivariant local degree $-1$ lifts
(`HasEquivariantCaps`). The choice of $b$ precedes the choice of $r$, and
$B$ is chosen before the endomorphisms.

The statement combines Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§7.4.2, p. 117, Proposition 7.5.1 and the argument of Corollary 7.5.4,
pp. 122–124, with the local action in §7.6, pp. 125–126. A quasi-lift of
the abelian quotient of the neutral fibre gives the required action with
finite stabilizers. The two product squares compare its action on the fibre
with the relative one, allowing application of `LocalProperGeneratorsStatement`.
