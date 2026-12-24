# Puncture formula for the regular gerbe action

This is a calculation of the local modification in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §4.15.1, pp. 84–86, derived in the
framed torsor model of `DiscFramedAction`.

Fix a smooth separated curve over a perfect field, a test algebra and a
finite set of closed marks with coordinates. As in `framedActionAt`, the
groups are affine, flat and locally of finite presentation and the
characteristic morphism is affine. Suppose the stabilizer evaluation
presents the gerbe on an open $U$ of the field space, that the inverse
image of the specified open $rs$ of the characteristic space lies in $U$,
and that the parameter lands in $rs$ away from the marks.

`gerbeActionAt` realizes the Picard modification $L$, the pair modification
$M$ and their translate under `localAction` for `gerbeFrames` simultaneously
on the disc at the chosen mark. The regular band gives simple transitivity
and the gerbe gives local conjugacy on the complement. With these two facts
and the identity section `unitSection` of the trivial centralizer torsor,
`framedActionAt` has precisely the frame action `restrictedFrames`.

`gerbeActionAt_apply` proves `PunctureFormula` for this realization by
`FramedDisc.compare_apply`. For any point $p$ of the open reference torsor
over the puncture, take the images of the identity and $p$ through the two
input modifications. Use the comparison isomorphisms to view these points
on the restrictions of the two global torsors. Their class in any chosen
disc model of the twist equals the image of $p$ through the translated
modification followed by its comparison to that model. The formula is
conditional on a point $p$ and requires no chosen trivialization on the
whole disc.
