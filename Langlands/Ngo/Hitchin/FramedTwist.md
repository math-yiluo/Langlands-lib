# Trivializations and frames on a translated pair

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.3 and 4.15,
uses twisting by the regular centralizer and gluing away from marked points.
The following construction derives the comparison on the complement needed
to keep the twist functorial in both the pair and the torsor.

Fix a reference $P$ with a regular action of $H$, a frame $i:P\to Q$,
and a rule `FrameTranslation` giving representatives $[r,q]$ of a twist
$Y$ of $Q$ by an $H$-torsor $R$. For a representing torsor $D.R$ of
relative frames of $Y$, `framing` sends $r$ to the frame
$p\mapsto [r,i(p)]$. The representative preserves the field. Equivariance
in the translating point follows by taking the unique element of the
structure group carrying $p$ to $h p$ and using diagonal invariance.
`FrameModel.existsUnique_hom` then supplies the map of torsors. It is an
isomorphism since maps of torsors are invertible.

For a pointed torsor $(I,s)$ and a model of the frames of $P$, `origin`
identifies the identity frame with $s$. Composing with `framing` and using
full faithfulness of relative frames gives `framedEquiv` from arrows
$I\to R$ to arrows $P\to Y$. The section constructions use flatness and
local finite presentation of $H$. `framedEquiv_apply` proves the value on
$p$ is $[g(s),i(p)]$, with sections pulled back to the test scheme.
`framedEquiv_naturality` compares changes of $R$, $Q$ and $Y$ compatible
with the representative formula.

`FramedAction` records the bijections and their joint naturality.
`HiggsFiber.restrictedFrames` constructs these data for `picardAction`
along a map to the family curve. It assumes affine structure group and
centralizer, regularity of the reference along that map, local relatedness
of the restricted fixed-field quotient objects to the reference, and an
affine, flat, locally finitely presented restricted centralizer. The
compatibility of representatives is `restrictedTranslation_map`, obtained
by pulling back `rep_twistMap`. This describes the action on frames without
asserting any representability of a product quotient.
