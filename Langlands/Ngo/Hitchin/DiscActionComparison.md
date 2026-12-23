# Restriction of framed translation

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15, pp. 84–85,
uses local modifications with identifications on the punctures. This module
computes those identifications for the translation defined via framed
gluing in `DiscAction`. It is a categorical consequence of the gluing
equivalences.

Let `e` and `p` describe gluing for the two inputs, with open references
`A` and `P`. A `FramedAction` supplies the bijections `B.identify` for a
functor `t` on global objects. Assume the category of open objects for
`p` is a groupoid. For tuples `X` and `M`, let `R` and `Q` be their
gluings and let `g` and `f` be the respective open identifications from
the references to the restrictions. The translated tuple is naturally
isomorphic to the restriction of `t(R,Q)` with open identification
`B.identify R Q f g`. In particular `actDisc` identifies its component at
`i` with the disc part of `t(R,Q)` framed by the composite of

1. the puncture restriction of `B.identify R Q f g`, and
2. the transition map of `t(R,Q)` at `i`.

The isomorphism is in a structured arrow category, so it preserves the
whole puncture identification. `glueDisc` gives the corresponding formula
for a single tuple before translation.

The proof first extends separation of a framed patch to a functor by using
the compatibility square for each transition. Separation after assembly
has identity comparisons on the disc objects. `patchComparison` uses the
inverse of the framed gluing comparison followed by the counit of framed
gluing applied to the global translate. Applying separation yields
`discComparison`. Taking components gives the stated formulas. This
calculation does not require the existence of an independently defined
local action.
