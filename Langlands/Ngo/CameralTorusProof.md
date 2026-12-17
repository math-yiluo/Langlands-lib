# Existence of the cameral torus

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.4 (p. 13, (1.4.2), §1.4.4), obtains
the torus over a regular parameter by twisting the split torus with root datum `P` by the
torsor of pairs of a frame and a point of the cameral cover. This module puts the pieces of
that construction together for [`CameralTorusStatement`](CameralTorus.md).

`cameralTorus_of_torsor` derives `CameralTorusStatement` from `ToralTwistTorsorStatement`
(in [`ToralTwistTorsor`](ToralTwistTorsor.md)): every twisted Weyl group acts simply
transitively on lifts of regular points (`Weyl.SimplyTransitive`). The theorem `cameralTorus`
proves `CameralTorusStatement` outright by applying `cameralTorus_of_torsor` to
`toralTwistTorsor`, the proof of `ToralTwistTorsorStatement` in
[`ToralTwistTorsorProof`](ToralTwistTorsorProof.md).

The proof takes the data of `CameralTorusStatement` and a parameter `c` landing in the regular
open, and then:

1. obtains an étale cover of `B` carrying both a frame and a cameral lift of `c` from
   `ToralTwist.locally_frame_lift` (in [`CameralLocalLifts`](CameralLocalLifts.md)), which
   uses the good characteristic hypothesis;
2. forms the étale torsor `ToralTwist.pairTorsor W c` of pairs of a frame and a cameral lift
   under `P.weylGroup ⋊[weylAction a] D` (from [`CameralFrames`](CameralFrames.md)). Its
   simple transitivity uses `ToralTwistTorsorStatement`, and its local nonemptiness uses the
   cover of step 1;
3. applies `ToralTwist.cameralTorus_of_frames` (from
   [`CameralTorusDescent`](CameralTorusDescent.md)) to this torsor. A pair is assigned to
   the section `mkPair s x`. Its compatibility with restriction holds by definition, and its
   compatibility with constant translations is `ToralTwist.pairAct_const`. The descent step
   uses `affineTwist` (the proof of `AffineTwistStatement` in
   [`AffineTwistProof`](AffineTwistProof.md)) at the universe of the semidirect product.
