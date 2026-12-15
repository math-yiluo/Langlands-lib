# Positivity of the nonstandard coroot coefficient

`Langlands.Endoscopy.Nonstandard.coefficientPositive` proves
`CoefficientPositiveStatement` from [LatticeCoefficient](LatticeCoefficient.md).
The argument derives the finiteness needed for the relative index convention there
from matching rational coroot lines and equivariance of the cocharacter map.

## Finite relative index from lines

Let $s,t$ be sets of vectors in one rational vector space, with $s$ finite.
Write $L_s=\mathbb Z\langle s\rangle$ and similarly for $t$. Suppose every
line represented by $s$ is represented by $t$. For each $x\in s$ choose
$y\in t$ on the same line and write $x=qy$. Then
$\operatorname{den}(q)x=\operatorname{num}(q)y\in L_t$. Taking the product
$n$ of these positive denominators gives $nL_s\subseteq L_t$ by linearity.
The empty product is one, so this includes an empty generating set.

Since $L_s$ is finitely generated, $nL_s$ has finite index in $L_s$ by
`AddSubgroup.isFiniteRelIndex_map_nsmulAddMonoidHom_of_fg`. Thus $L_t$ has
finite relative index in $L_s$, hence also in $L_s\cap F$ for any additive
subgroup $F$. The subgroup $F$ itself has relative index one there. Taking
the intersection on the left gives `finiteRelIndex_fixed_span`, namely

$$
[L_s\cap F : L_s\cap L_t\cap F]<\infty.
$$

## A common fixed space

Work in $V=Y_{B,\mathbb Q}$. Let $F$ be the simultaneous fixed space in $V$
for the inverse coweight equivalences of the second action after base change.
For $D=A,B$ use $e=\psi_*$ and $e=\mathrm{id}$ respectively to map
$Y_{D,\mathbb Q}$ to $V$. The composite $f(y)=e(1\otimes y)$ is injective
by `Module.Flat.tensorProduct_mk_injective` and invertibility of $e$.
Here $Y_D$ is free over $\mathbb Z$, hence flat, and $\mathbb Z$ acts
faithfully on $\mathbb Q$.

Equivariance holds by `CommonAction.compat` for the first map and by definition
for the second. Consequently an integral $y$ is fixed exactly when $f(y)\in F$.
Also, $f$ takes the integral coroot span onto the integral span of the images
of the coroots. Combining these facts, `map_invariantCoroots` identifies the
image of the integral fixed lattice with the intersection of that span and $F$.
This retains all fixed linear combinations, including those involving coroots
permuted by the action.

## The two comparisons

`CommonAction.commensurable_transported` takes any subsets $S,T$ with matching
coroot lines. Apply the finite relative index result in both directions to the
finite sets $s=\psi_*(A.\mathrm{coroots}(S))$ and $t=B.\mathrm{coroots}(T)$
and the same $F$. This proves commensurability of the second invariant lattice
and the transported first invariant lattice.

For the full sets, the matching hypothesis is `Isogeny.coroots`. For the Levi
subsets, it is `LeviPair.coroots`. In each case both ordinary indices in
`relativeIndex` are nonzero natural numbers. Their rational quotient is positive,
with the index in the second lattice in the numerator. Dividing the ambient
relative index by the Levi relative index therefore gives a positive coefficient.
