# Twisting a framed torsor by an integral action

For a homomorphism \(\theta:J\to G\) over the disc, an
`IntegralAction` on a framed left \(G\)-torsor is a left \(J\)-action
on the whole torsor commuting with \(G\). At the frame \(r\) it must
satisfy \(h\cdot r=\theta(h)^{-1}\cdot r\) after arbitrary base change
of the puncture. With the diagonal quotient convention, a twisting
torsor with frame \(h\) on the trivial torsor then translates \(r\)
by \(\theta(h)\).

`IntegralAction.twist` equips the twisted torsor with the image of
the two frames. For affine groups, `exists_twist` reduces its existence
to `TwistedTorsorStatement`. The construction isolates the twisting
step in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.3.
There the extension of the action uses the regular centralizer. Here
it is an input.

For \(J\) flat and \(G\) affine, `twist_rel` proves independence of
the representatives and choices of integral actions. A frame-preserving
torsor isomorphism intertwines the actions by `compatible`. Indeed the
two natural equivariant rules agree on the frame, hence over the whole
puncture. The product of the acting group and the torsor is flat over
the disc, so the pulled back puncture is schematically dense. The
target torsor is affine over the disc and hence separated. This gives
equality everywhere by `ext_with_parameter`.
