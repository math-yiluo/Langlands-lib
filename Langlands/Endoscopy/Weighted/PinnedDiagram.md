# The corrected geometric origin and the Levi unit test

`Unramified.PinnedLevi.space` uses the rational origin to identify the
geometric twisted Levi with the geometric group. The right action uses
the automorphism induced by `T.δM`. Its inverse is induced by the inverse
scheme automorphism, and `action_one` computes the adjoint action at one.

The two origins correspond to the conventions of Waldspurger, *À propos
du lemme fondamental pondéré tordu*, §§1.10–1.11, pp. 117–118 and §2.1,
p. 122. `exists_correction` assumes `DiagramPinnedOriginStatement` and the
center and torus conditions in `Reference`, in addition to the data in
`PinnedLevi`. It specializes that statement at one, retaining the torus
point $t$, the cocycle $t\sigma(t)^{-1}$, the pinned origin $\delta$
and the correction $x$ in `Correction`. The identity $x\delta=1$ gives
the required rational coset. `PinnedField.geometric_correction` identifies
the image of $x$ with the inverse of the correction in the finite chart.
These facts yield `Compatible` for the construction in `PinnedCoordinates`.

`unit_iff` gives the unit test in the original ambient space for every
point of the twisted Levi. Write the point as a translate of the chosen
base and lift the translating element by the rational Levi isomorphism.
Left equivariance in both charts and injectivity of their orbit maps
reduce the claim to the compact subgroup test in `Correction`.

`Target` specifies a rational endoscopic argument map and asks each
original matching diagram to give a joining frame. With this input,
`Target.diagram` and `Target.model` give `DiagramLevi` and
`DiagramLeviModel`, including the geometric source, its rational Levi
isomorphism and the integral intersection. For a realized row with
unramified twisted point, `Target.ambient` derives `AmbientTwist` from
the group identification of the row and the action at the corrected
origin. No converse matching criterion is assumed in `Target` or
proved here.
