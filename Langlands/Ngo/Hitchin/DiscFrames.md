# Patches framed on the complement

The gluing maps of Ngô, *Le lemme fondamental pour les algèbres de Lie*
(2010), §4.15, p. 84, fix the reference pair or torsor on the complement
of a finite set. This module extracts the categorical step from the indexed
patch description in `DiscPatching`.

Let $U$ denote the category on the complement, $V_i$ those on the discs and
$W_i$ those on their punctures, with restrictions $L_i$ and $D_i$ to $W_i$.
For $A$ in $U$, `Modifications L D A` is the product of the categories of
arrows $L_i A → D_i M_i$. In the application these are isomorphisms.
`assemble` puts those arrows into the patch with open object $A$, framed
by the identity. A framed arrow between two such patches is forced to be
the identity on the open. Its remaining components are precisely the
arrows in the product, giving full faithfulness. If $U$ is a groupoid,
`separate` transfers an arbitrary open frame to the punctures and
`assembleIso` exhibits essential surjectivity.

Given an equivalence from a global category to the patches, `equivalence`
therefore identifies the product with global objects framed on the open,
by transport of structured arrows. `glue` applies the inverse patching
functor after discarding the frame. `glueHomEquiv` describes the resulting
arrows between glued objects, even for distinct reference objects. One
chooses an arrow on the open and then a tuple of local arrows compatible
with its restrictions. This follows from full faithfulness of inverse
patching and the commuting squares defining morphisms of patches.
