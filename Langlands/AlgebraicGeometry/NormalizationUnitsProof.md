# Descent and framed lines on the normalization of a curve

`Langlands.AlgebraicGeometry.normalizationUnits` proves
`NormalizationUnitsStatement` from `Langlands.AlgebraicGeometry.NormalizationUnits`.
The statement concerns Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§5.1, p. 90. The proof below uses Zariski covers and transition units.

Let $\xi:Z\to Y$ be the normalization in the statement. The dense open $D$
on which $\xi$ is an isomorphism implies dominance. As $Y$ is reduced,
$\xi$ is schematically dominant. Finiteness gives quasi-compactness, so the
pullback of functions is injective over every open of $Y$. In particular,
the induced morphism of sheaves of units is a monomorphism (`mono_inclusion`).

## Descending a line

Suppose a cover $(T_i)$ of $Y$ comes with frames $e_i$ of a line on the
preimages and units $g_{ij}$ on $T_i\cap T_j$ such that
$e_j=\xi^*g_{ij}\,e_i$ on the preimage of each overlap. The transition units
upstairs satisfy the cocycle condition. Injectivity on functions over triple
overlaps implies the same condition downstairs (`reflect_cocycle`). The
lemma `descend` takes the line glued from the $g_{ij}$. The pullback
isomorphism for cocycle gluing and the isomorphism defined by the $e_i$
identify its pullback with the original line, sending the pulled-back
standard generators to the prescribed frames.

For `essential`, take any line on $Z$. At each $x\in Y$, choose an affine
neighborhood. Its preimage is affine by finiteness. On this preimage the
finite-points generating section lemma supplies a section whose
trivialization locus contains the preimage of a neighborhood of $x$.
Restricting gives a frame there (`frame_near_fibre`).

Projectivity over the field gives properness, hence local finite type and
quasi-compactness, so $Y$ is Noetherian. In the presence of $x$, purity
shows that the supremum of the dimensions of the irreducible components
is one. Thus the complement of $D$ is a finite set of closed points.
Shrink the neighborhood of $x$ by deleting all of these points except
possibly $x$ (`frame_avoiding`). The resulting cover is indexed by the
points themselves. Two distinct indices have overlap contained in $D$,
where every transition unit lifts by the isomorphism on functions. On a
diagonal overlap one lifts the identity. Applying `descend` proves essential
surjectivity. Taking the dimension argument inside the construction at $x$
allows the same proof to cover the empty scheme.

## The sheaf quotient and the frame convention

`NormalizationUnits.classification` works for any morphism injective on
functions over all opens. Write $Q$ for the cokernel of the inclusion of
units in abelian sheaves and $q$ for the projection. The groups of sections
of $Q$ use additive notation. For a rigidified line $L$, write $F_L$ for
the image of $1$ under its specified isomorphism from the structure module
on $Z$ to $\xi^*L$. In `Represents`, a unit $v$ over $\xi^{-1}U$ represents
$L$ if some frame $e$ on $U$ satisfies

$$F_L=v\,\xi^*e.$$

Such representatives exist locally. Changing the frame multiplies $v$ by
a pulled-back unit, so its image under $q$ is unchanged. Representatives
restrict, and the images therefore glue to a section $c(L)$ of $Q$ on
$Y$ (`matches_exists`). The predicate `Matches` records the resulting
equality for **every** representative on any open.

`Represents.local_iso` verifies the local description in the statement.
Pull $e$ back to a global frame on the open subscheme $U$. Its section
morphism is an isomorphism because it acts bijectively on sections over
every open. To see that it preserves the rigidifications, evaluate both
maps from the structure module at $1$. The pullback comparisons for the
restriction square carry the restricted pullback of $e$ to the pullback
of its restriction (`square_frame`). The scalar becomes the image of $v$
under the inverse of the canonical isomorphism on sections of the open
subscheme. This gives the frame of `withUnit` with precisely that scalar.
Taking the inverse isomorphism gives the direction required by `Describes`.

## Fibres, surjectivity and tensor product

An isomorphism of framed lines transports representatives, hence preserves
$c$. Conversely, if $q(v)=q(w)$ on an open, exactness at the middle term
of the sheaf sequence and monicity give a unit downstairs pulling back to
$v/w$ on that open (`lift_ratio`). For two lines with equal section,
change their local frames so they have common representatives $v_i$.
The transitions of both sets of frames pull back to $v_i/v_j$ on each
overlap. Injectivity identifies the transitions downstairs, giving an
isomorphism through the same glued line. The common representatives show
that the isomorphism respects the specified frames (`matches_iso`). The
auxiliary result `thin` also proves uniqueness of a morphism if it exists,
by testing equality after pullback in local frames of its target.

For any global section of $Q$, local surjectivity of the sheaf epimorphism
$q$ gives lifts $v_i$ on a cover. On $Z$ take the structure module with
local frames $v_i^{-1}\cdot 1$. Their transition units $v_i/v_j$ lift by
`lift_ratio`. Apply `descend` and use the inverse of its pullback
isomorphism as the rigidification. The $v_i$ now represent this framed
line, proving surjectivity by local equality of sections (`surj`).

Finally, `pull_tsec` computes the canonical pullback comparison on pure
tensors using the pullback adjunction and the presheaf tensor map before
sheafification. Under this comparison the tensor rigidification sends $1$
to $F_L\otimes F_M$ (`tensor_frame`). Thus on any common trivializing open
the product of the representatives represents the tensor line. Applying
$q$ turns multiplication into addition. Equality on a common cover gives
$c(L\otimes M)=c(L)+c(M)$ (`matches_mul`).
