# Lifting geometric points of the resolution along a tower

Kaletha, *Global rigid inner forms*, §3.5, (3.17) resolves the finite
bands by pairs of tori. For the local comparison one needs to lift the
second torus component of a change of representatives in the inverse limit
complex over an algebraically closed field. `Resolution.IsogenyLift` records
such a lift. `IsogenyLift.ofCompatible` constructs it for every compatible
family $u_n\in U_n(K)$ over an algebraically closed field $K$. Here $U_n$
is the second torus of the resolution.

For any inclusion of abelian groups, `Points.pull_surjective_algClosed`
proves surjectivity on $K^\times$-valued characters. Every unit has an
$n$th root for $n>0$, so the additive form of $K^\times$ is divisible.
Mathlib's Baer criterion extends the character. Applied to the kernel
inclusion $X_i\to Y_i$ and to character inflation, this gives both
surjectivity of the isogeny and surjectivity of the band transitions.

`isogeny_lift_down` first takes any lift $t$ at the higher level. The
ratio of the prescribed lower lift to the projection of $t$ lies in the
kernel of the lower isogeny. By `isogeny_eq_one_iff` this is the image
of a band point, which lifts to the higher band. Multiplication by its
image corrects $t$ without changing the isogeny value. Recursion gives
a lift compatible at successive stages, and transitivity of `downT`
gives compatibility at every pair of stages.
