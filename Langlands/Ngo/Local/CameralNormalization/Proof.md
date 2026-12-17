# Normalization of the local cameral algebra

`CameralNormalization.cameralNormalization` proves `CameralNormalizationStatement`.
It relates the pointed monodromy of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS **111** (2010), (3.7.3) on p. 47, to
the Weyl action on the normalization used on p. 49 before Proposition 3.8.2.
The argument below gives the corresponding calculation on coordinate rings.

## The generic fibre

Write $S$ for the polynomial ring on the toral Lie algebra, $W$ for the
Weyl group and $a:S^W\to R=K[[t]]$ for the arc. Base change of the basis
in `toralCoverFree` gives a basis of $C=R\otimes_{S^W}S$ over $R$ of
cardinality $|W|$. Thus $A=F\otimes_R C$ has dimension $|W|$ over
$F=K((t))$.

The nonzero image of the discriminant stays nonzero under the embeddings
$R\hookrightarrow F\hookrightarrow\Omega=F^{\mathrm{sep}}$. In `exists_lift`,
`toralRegularPoints` gives a geometric lift $x:S\to\Omega$ and simple
transitivity on lifts. Every $\sigma\in I=\operatorname{Gal}(\Omega/F)$
fixes the values of $a$. Comparing $x$ with $\sigma x$ gives a unique
Weyl element, as required by `HasFreeOrbit`. This use of regularity concerns
the generic point and allows the discriminant to vanish at the closed point.

Given any such $x$ with orbit homomorphism $\pi:I\to W$, `exists_eval`
extends it twice by the universal property of the tensor product to obtain
an $F$-algebra map $y:A\to\Omega$ with
$$
y(\ell\otimes(r\otimes f))=\ell r\,x(f).
$$
On these tensors the defining equation of monodromy gives
$\sigma(y(z))=y(\pi(\sigma)z)$, and additivity extends the equality to $A$.
If two translates of $y$ coincide, their restrictions to $S$ coincide.
Composing with the inverse of the second Weyl element shows that their
quotient and the identity both realize the action of $1\in I$ on $x$.
Uniqueness gives equality of the two Weyl elements (`orbit_inj`).
The resulting $|W|$ distinct points of $A$ give étaleness over $F$ by
`etale_of_points`.

## The integral branch and its closed point

For each lift as above, $\ker\pi$ is open and normal. The infinite Galois
correspondence identifies it with the subgroup fixing $L=\Omega^{\ker\pi}$,
so $L/F$ is Galois. By `weylOrderUnit`, $|W|$ is invertible in $K$.
The degree calculation in `tameFactorization` gives a finite extension
of degree $|\pi(I)|$ nonzero in $K$. Hence `coordinates` applies to $L$.

Let $B$ and $D$ be the integral closures of $R$ in $A$ and $L$ respectively.
Applying `orbit` to $y$ and these coordinates gives a surjection $r:B\to D$
with values prescribed by $y$. The tensor formula gives $x(f)$ on the
pullback of $1\otimes f$. Equivariance and unique descent of every integral
equivariant tuple complete `IsCameralBranch`. The same argument gives a
surjective residue $s:D\to K$ over the constant term map. The stabilizer
of $s\circ r$ is $\pi(I)$, and every $R$-algebra map $B\to K$ is of the form
$z\mapsto s(r(wz))$ for some $w\in W$.
