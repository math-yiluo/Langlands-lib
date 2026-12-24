# Cancellation on ordinary Jordan orbits

`RankTwoMoments.jordanUnitaryTriangle` varies the off-diagonal entry of a repeated-diagonal triangle in the real or complex model at one infinite place. It conjugates the triangle by a fixed unitary and leaves the rest of the tuple unchanged. This construction joins the local coordinate computation in `KPJointJordanModel` to the signed integral in `KPJointJordanTriangle`.

`jordanDilation_coordinates` gives the whole infinite tuple on the adèlic orbit for a nonzero selected coordinate. `splitSource_jordanUnitaryTriangle` drops the unitary conjugation inside the positive-centre integral by the bi-invariance of each translated spherical slice. `signed_triangle_change` pushes the additive Haar measure along a continuous additive equivalence, applies the signed triangle identity there, and pulls integrability and the integral back.

Under the signed place-mass equation, `signed_linear_jordanCancellation` proves `JordanArchCancellation` for every rational unit and every family of finite factors. They stay constant on the line, so the change of variable applies with their product as a fixed multiplier. The conclusion includes integrability along the local dilation line and vanishing of its integral whenever the selected coordinate is nonzero.
