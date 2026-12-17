# The inertia conductor and the toric rank of the special fibre

`cameralRank` proves `CameralRankStatement` by applying `FixedWeil.rank`
to the branch supplied by `CameralNormalization.cameralNormalization`.
The formula is the observation following Corollary 3.8.3 on printed
p. 49 of Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS **111** (2010). The group is given by the fixed Weil
functor of Proposition 3.8.2. The conductor is defined in (3.7.4), p. 47.

Let $K$ be algebraically closed and write $R=K[[t]]$ for the geometric
disc ring. Let $X$ and $W$ be the character lattice and Weyl group of the
reduced root datum. The arc sends the root discriminant to a nonzero
power series, which need not be a unit. The chosen geometric generic
lift with free $W$-orbit determines the homomorphism $\pi$ of (3.7.3).
Set $I=\operatorname{im}\pi$.
By `weylOrderUnit`, good characteristic makes $W$ finite with order
invertible in $K$. Since $|I|$ divides $|W|$, its image in $K$ is nonzero.

The cameral algebra is finite free over $R$ and étale over $K((t))$ by
`CameralNormalization.cameralNormalization`. Thus `NormalizedCover.normalization`
gives finiteness of its normalization $B$ over $R$. Projection $r$ to
the branch of the chosen lift followed by its residue map $s$ gives an
$R$-algebra map $p=s\circ r:B\to K$, where $R$ acts on $K$ by the
constant term. The same branch description gives the two orbit facts
needed below. The stabilizer of $p$ is $I$, and every $R$-algebra map
$B\to K$ has the form $z\mapsto p(wz)$ for some $w\in W$.

Let $H$ be an affine commutative group scheme over $R$ representing
the fixed Weil functor for $B$ with the Weyl action on $X$.
Then `isAffine_specialFibre` gives affineness of $H_K$, and
`specialPointsIso` restricts the representing isomorphism to
$K$-algebras. Applying `FixedWeil.rank` at $p$ gives

$$
\operatorname{splitRank}(H_K)=\operatorname{rank}_{\mathbb Z}(N_I X),
\qquad N_I x=\sum_{g\in I}g x.
$$

This step allows a nonreduced special fibre of the cover.
Since $|I|$ is invertible in $K$, the norm
image has rank equal to the dimension of the inertia-fixed toral Lie
algebra. In `conductor_add_normRank` this gives
$c(\pi)+\operatorname{rank}_{\mathbb Z}(N_I X)=\operatorname{rank}_{\mathbb Z}X$.
Casting to the extended natural numbers and commuting the summands gives
$\operatorname{splitRank}(H_K)+c(\pi)=\operatorname{rank}_{\mathbb Z}X$.
