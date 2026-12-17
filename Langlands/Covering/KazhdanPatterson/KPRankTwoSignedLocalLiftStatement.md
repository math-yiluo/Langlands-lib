# A signed local lift at rank two

`KPRankTwoSignedLocalLiftStatement` assumes `KPMetaplecticCorrespondenceStatement`
and works over a nonarchimedean local field of characteristic zero. The cover
is given by a Steinberg pushout in rank two with determinant twist zero and
Hilbert pairing in either convention. Fix a faithful coefficient character,
a local splitting datum and a Haar measure on the linear group.

Suppose the trace of an irreducible admissible linear representation $\pi$
is nonzero on the linear member of some `KPStarOrbitalMatch` whose covering
member is anti-genuine. Then there is a genuine smooth representation $L$,
an admissible linear representation $\xi$ with `IsKPCharacterLift` for
$(L,\xi)$, and a single $w\in\{1,-1\}$ such that
$$
\Theta_\pi(f)=w\Theta_\xi(f)
$$
for every such matched pair $(k,f)$ for the fixed measure.

This is a local criterion for the signed factors in the discrete orbital
comparison. Its origin is the rank-two classification in `rankTwo_target_dichotomy`
together with root-sum cancellation. The nonzero trace detects the scalar
character on roots of unity. At a reducible principal series the full induced
trace can vanish on every match, in which case additivity makes the traces of
the two constituents negatives of one another. The conclusion allows the
special constituent to serve as $\xi$ in that case.
