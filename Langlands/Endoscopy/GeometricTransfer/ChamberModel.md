# Regular directions and the supported dual

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.2, pp. 124–125, describe the real local test space by Taylor series
and its geometric dual by restrictions of constant coefficient differential
operators. Here one may use just the normalized directional derivatives
from a nonempty open patch in each chart.

Fix a support set `S`, a closed coefficient presentation `J` of `A.Local S`,
and rays over `S` whose coefficients separate this quotient.
`ArchOrbital.Ray.model` gives another closed presentation with coordinates
indexed by pairs of a ray and an order. Indeed `JetModel.unrestricted`
realizes the ambient product as a jet space. The closed embedding theorem
of `JetSplitting` then applies to the injective coordinate map.

`JetDual.span_of_injective` shows that a separating family of continuous
linear forms spans the continuous dual when every algebraic functional on
that dual is evaluation. The common zero space of the span is zero, so
taking its annihilator recovers both the original span and the full dual.
The presentation `J` supplies the evaluation hypothesis. `Ray.span_localRead`
applies this argument on the quotient. `Ray.span_read` maps the span back
along localization using `supportedEquiv`, giving precisely `A.supported S`
inside the continuous dual of `A.Q`. This is an algebraic span, so each
distribution uses only finitely many directions and orders.

`Chamber.model` and `Chamber.span_regular` specialize the two conclusions
using `Chamber.regular_injective`. They assume the rays lie over `S` and
that if all homogeneous Taylor terms vanish on the full chart spaces
then the localized test is zero. The open patches suffice because each
homogeneous term is analytic on its entire vector space. The original
closed presentation and the full Taylor criterion are hypotheses here.
