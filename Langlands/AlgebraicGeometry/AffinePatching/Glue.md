# Gluing affine schemes by matching sections

For a span $X \leftarrow Z \rightarrow Y$ over $S$, `IsGluing` asks that
the relative coordinate rings of a cocone with vertex $P$ form a pullback
in the category of presheaves on the affine opens of $S$. In particular
this gives a ring pullback on each affine open (`IsGluing.app`).

If $X,Y,Z$ are affine over $S$, `exists_gluing` constructs such a cocone
with $P$ affine over $S$. First form the pullback of presheaves, with
structural map from the rings on the base. Restriction between affine
opens is flat, by flatness of the identity and the criterion on affine
opens. The three coordinate rings in the cospan commute with these base
changes. The lemma `pushout_pullbacks` of
`Langlands.CommutativeAlgebra.BeauvilleLaszlo.Square` therefore proves
that the pullback does too. Now apply `realize` and lift both projections
to scheme maps using `exists_comap`.

For affine schemes over $S$, the cocone commutes by faithfulness of the
coordinate description. It is a pushout among schemes affine over $S$
(`IsGluing.desc`), because the ring maps into a pullback correspond to
compatible pairs and all maps commuting with the structural maps come
from unique morphisms over $S$. Finally, `isGluing_of_local` tests a
commuting cocone of affine schemes by ring pullbacks on a cover of the
base by affine opens. The comparison from the constructed gluing to the
given cocone is locally an isomorphism by uniqueness of pullbacks and
hence an isomorphism by `isIso_of_local`.

This is an internal construction for affine patching. No hypothesis on
the maps in the span is needed, and the construction alone makes no
assertion about recovering the pieces by base change.
