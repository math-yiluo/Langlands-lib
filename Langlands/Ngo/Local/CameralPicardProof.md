# The normalized cameral model and the local Picard dimension

`cameralPicard` proves [`CameralPicardStatement`](CameralPicard.md), the
local Picard part of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 3.7.5 and §3.8, pp. 47–49. The proof applies `cameralPicardOf`
to `picardKernel`, `smoothAffineGrassmannianFiniteType`, `cameralRank`
and `lieDefectIndex`.

Let $B$ be the cameral algebra of the arc $a$ over $R=K[[t]]$, and
$\widetilde B$ its normalization in the generic fibre. The group $G$
comes with a comparison to the fixed Weil functor for $B$. We use its
generic isomorphism to construct the model and its tangent comparison
to compute the dimension.

## The model and the quotient

By `weylOrderUnit`, the Weyl group $W$ is finite with order invertible
in $K$. Since the discriminant is nonzero along the generic point,
`CameralNormalization.cameralNormalization` gives a finite free $B$ over
$R$ with étale generic fibre. With `LinearSpringer.branchExtension` and
`picardKernel`, these facts let [`hasNormalizedPicard`](NormalizedPicard.md)
construct a finite type Néron model $H$ representing the fixed Weil
functor for $\widetilde B$. The integral points form the greatest bounded
subgroup. The valuation identifies the geometric Picard classes of $H$
with a discrete lattice for each presentation by finite type stages.
The map from the Picard functor of $G$ to that of $H$ is surjective on
points over algebraically closed extensions and has an affine kernel
of finite type.

## Computing the dimension

Write $X$ for the character lattice and $\mathfrak t=(K\otimes_{\mathbb Z}X)^\vee$.
By [`lieDefectIndex`](LieDefectIndexProof.md), the invariant space

$$
  E=\big((\widetilde B/\operatorname{im} B)\otimes_K\mathfrak t\big)^W
$$

is finite dimensional. For **every** smooth affine commutative representative
of the normalized functor, [`lieColength_eq`](LieColength.md) uses the
tangent comparison and invertibility of $|W|$ to identify the Lie colength
of the map from $G$ with $\delta=\dim_K E$.

`smoothAffineGrassmannianFiniteType` provides presentations by finite type
stages for $G$ and for every such representative. In `dim_of_normalized`
we choose a presentation of the particular $H$ supplied with the quotient.
`PicardQuotient.dim_eq` then equates the dimension of **any** presentation
of the source with the Lie colength through the dimension of the kernel.
Substituting the calculation for $H$ gives $\delta$, cast into `WithBot ℕ∞`.

## Conductor and discriminant

`cameralMonodromyOfRegularArc` gives a geometric generic lift and, for each
lift $x$, a free orbit and a unique factorization of monodromy through tame
inertia. The image of any inertia element acting by a primitive $|W|$-th
root of unity on a $|W|$-th root of $t$ generates the monodromy image.
Its fixed space in $\mathfrak t$ has codimension $c_x$, the conductor.
Using the same lift and free orbit, `cameralRank` and `lieDefectIndex` give

$$
  \operatorname{splitRank}(H_K)+c_x=\operatorname{rank}_{\mathbb Z}X,
  \qquad 2\delta+c_x=\operatorname{ord}_t(a(\operatorname{disc}_{\mathrm{root}})).
$$

Here $H_K$ denotes the special fibre, and the rank identity holds for every
smooth affine commutative representative of the normalized functor.
