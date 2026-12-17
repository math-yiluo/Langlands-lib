# Extending an upper bound on the generic affine rank

`Langlands.AbelianScheme.chevalleyRankGenericBound` proves
`ChevalleyRankGenericBoundStatement`. For a smooth commutative group with
geometrically connected fibres over the spectrum of a domain of finite type
over $\mathbb Z$, a bound $t\leq n$ on the geometric affine rank at the
generic point holds on an open neighbourhood of that point. The proof uses
the geometric witness in the definition of the locus directly, so it does
not need the separate well-definedness premise.

## A model for the homomorphism

Write $S=\operatorname{Spec}R$ and let $\operatorname{Spec}L\to S$ be the
geometric point witnessing the bound. Since the group $P$ is geometrically
connected, the Chevalley quotient can be taken on all of $P_L$. Denote it by
$q:P_L\to A$. Its kernel is smooth of dimension $t$.

`abelian_model` uses `AbelianScheme.subalgebraDescent` to define the abelian
variety over a finitely generated subring of $L$. Adjoin generators for this
subring to the image of $R$ in $L$, and base change the abelian scheme to the
resulting $R$-algebra $B$. The group $P$ is quasi-compact by the criterion
using its smooth connected residue fibres. Its source is locally noetherian,
so it is also quasi-separated. `model` applies `FiniteCoefficient.homGeneral`
over $B$ to descend the homomorphism after adjoining finitely many more
coefficients. This gives a finite presentation morphism $p:Y\to S$ of affine
noetherian schemes, a lift of the chosen geometric point to $Y$, a group
$G$ isomorphic to $P_Y$, and a homomorphism $g:G\to C$ to an abelian scheme.
The kernel $K$ of $g$ pulls back to a group isomorphic to the kernel of $q$
by the kernel comparison for commutative squares and for base change.

## A dimension bound on the model

`unitDim` evaluates relative local topological dimension at the identity.
This commutes with base change by compatibility of the unit with pullback
and `relativeTopologicalKrullDimAt_baseChange`. The points of $Y$ where
this dimension for $K$ is at most $n$ form an open set $W$ by openness of
the relative dimension sublevel set and continuity of the unit section.
The chosen lift lands in $W$ by the dimension of the smooth geometric kernel.

For $w\in W$, take a geometric point above $w$. The smooth connected affine
kernel of a Chevalley quotient of the corresponding fibre of $P$ maps
trivially to the abelian fibre of $C$. It therefore embeds as a closed
subscheme of the fibre of $K$, taking identity to identity. `local_le`
compares dimensions at this point by restricting the embedding to the
preimage of an open neighbourhood realizing the target's local dimension.
The source is smooth over a field, so this local dimension bound gives the
bound on its dimension, the affine rank at $p(w)$. This argument requires no
smoothness or surjectivity of $g$ on the whole model.

Finally $W$ is constructible since $Y$ is noetherian. By Chevalley's theorem
$p(W)$ is constructible, and it contains the generic point. Constructible
membership is constant on a neighbourhood of the generic point of an
irreducible space, giving the required open subset of $S$.
