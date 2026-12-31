# Proof of simultaneous occurrence

`heckeIndividualFactors` proves
[`HeckeIndividualFactorsStatement`](HeckeIndividualFactors.md).
For topologically irreducible unitary actions, separate local occurrences
and a nonzero global vector fixed by the outside units give a nonzero
continuous multilinear intertwiner whose values are fixed by those units.
The individual intertwiners need not take values in this fixed space.

## Inserting one factor

Write $P$ for the local action and $R$ for the global one. Let $i$ insert
this one group. Every element of the adelic group has the form $c i(k)$
where $c$ commutes with the image of $i$. Consider the closed space $D$ of
bounded intertwiners from $P$ to $R\circ i$. By
`exists_eq_scalar_of_unitary_commute` the bounded self-intertwiners of
$P$ are scalars. Consequently `boundedIntertwinerEvaluationIsometry`
gives a linear isometry $J_w(T)=Tw$ on $D$ for every unit vector $w$.
Its range is closed because $D$ is complete in the operator norm.

Given a nonzero global vector $y$ and a nonzero intertwiner $T$, we can
choose $c i(k)$ with

$$
\langle y,R(c i(k))T w\rangle\ne 0.
$$

Indeed $T w$ is nonzero by isometry. Vectors whose translates are all
orthogonal to $y$ form a closed invariant subspace. It excludes $y$ by
the identity translate, so global irreducibility makes it zero.
Now $R(c)T$ is still an intertwiner. For the unit vector $u=P(k)w$ we have

$$
R(c i(k))T w=R(c)T P(k)w=J_u(R(c)T).
$$

Let $p$ project orthogonally onto the range of $J_u$ and set
$L=J_u^{-1}p$, a bounded linear map into $D$. The displayed inner product
shows that $y$ is not orthogonal to this range, so $L(y)u=p(y)\ne 0$.
For any $b$ commuting with the inserted group, $R(b)$ and $R(b^{-1})$
preserve the range. Unitarity and uniqueness of orthogonal projection
imply $L(R(b)x)=R(b)L(x)$. Membership in $D$ gives the identity
$R(i(g))L(x)v=L(x)P(g)v$.

## Induction over the displayed places

`finiteSetDecomposition` splits off the away kernel, which contains the
outside units and commutes with the displayed product. Transport the
product through the given group isomorphism. Splitting a tuple into its
$v$-component and the tuple with entry $v$ replaced by $1$ gives the
one-factor decomposition above, since disjoint coordinates commute.

Begin with the constant map taking the prescribed nonzero fixed value.
For each subset of places maintain a continuous map $A$ which depends
only on the selected coordinates, is linear in each of them and
intertwines the subgroup supported on them. Every value must be fixed by
the outside units, and some value $A(a)$ must be nonzero.

For a new coordinate $v$, use its separate occurrence and take $y=A(a)$
in the construction of $L$. Define

$$
A'(b)=L(A(b))b_v.
$$

Replacing $a_v$ by $u$ leaves $A(a)$ unchanged, so $A'$ takes the nonzero
value $L(y)u$ at the modified tuple. Continuous bilinear evaluation gives
joint continuity. In each old variable the vector $b_v$ stays fixed, and
in the new variable $A(b)$ stays fixed, proving separate linearity.
The commuting identity for $L$ retains equivariance in the old variables
and invariance under the outside units. The intertwiner identity gives
equivariance at $v$. At the full set the separate linearity identities
and joint continuity define the `ContinuousMultilinearMap` required by
`TestAction.OccursAt`. This includes the empty set, where the initial
constant map already suffices.
