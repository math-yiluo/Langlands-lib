# Twisting on a disc with a puncture frame

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15, pp. 84–85,
uses the local action of centralizer torsors in the product formula. This
module compares a global twist with a quotient formed over an individual
disc. It uses the auxiliary action obtained by restricting the evaluation
of the stabilizer on the global pair.

Fix a characteristic parameter, a stabilizer evaluation, an affine group
and an affine commutative centralizer over the characteristic space. Write
`Q` for a pair with this parameter and `R` for a centralizer torsor. Let
`U ← K → D` be a diagram over the curve family, modelling the open,
puncture and disc. `Q.DiscTwist E R D` is the type of twisted torsors formed
on `D` from the two restricted torsors and the restricted action. One
such model is `pullbackTwist`, obtained by pullback from the global twist.
For **any** model `W`, `discPair` equips its quotient torsor with the
descended equivariant map into the prescribed field space. `discComparison`
is an arrow in the groupoid of pairs from the restricted global twist
to this pair. On representatives it carries the image of `(r,q)` to the
image of `(r,q)` in `W`.

To compute the frame, assume the regularity and local relatedness
hypotheses of `restrictedFrames` on `U`, and that the restricted
centralizer there is affine, flat and locally of finite presentation.
Choose the section normalizing the reference torsor and a point of the
reference pair over `K`. Each open frame then determines a puncture
section of the corresponding direct restriction. `disc_frame_apply`
proves that the puncture section induced by the translated frame maps
under `discComparison` to the image of the two input sections under the
quotient map of `W`.

The proof verifies invariance and the representative formula for the
field by pullback. `compareTwists` applies the map of twisted torsors
induced by the two identities, checking the field equality on
representatives. `open_frame_apply` evaluates the open identification
using `FrameTranslation.framedEquiv_apply`. Applying
`DiscFrames.point_binary_of_open` transports the formula to the disc,
where the comparison carries representatives to representatives. No
choice of a splitting of the group on the disc is required. Identifying
the restricted action in loop coordinates is a separate comparison.
