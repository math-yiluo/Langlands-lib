# The principal twist on a tempered inducing block

`PrincipalTwistStatement` compares two realizations of a GL factor in a
signed Levi presentation. It is derived from Arthur’s extension in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §1.4, pp. 18–19, ECR1 on p. 21 and the reflection
calculation in Lemma 6.3.1, pp. 106–107. The formulation with a character
and a cycle is for the ordered transfer in `CoTempered.OrderedSingle`.
A nonzero total flip means odd parity of the number of flips, independently
of the cycle length.

Fix a slot `j`. On the inducing side there is a standard source `Z`, a
descent `U` and a continuous group twist. In the strict degree range of
this slot assume irreducibility of its standard module and tempered GL
coordinates for its quotient, twist and Whittaker datum. On the principal
side of an endoscopic key `y` assume `PairedExtension.Standard`, with
irreducible standard module, ECR1 and existence of principal matches on
all tests. For a realized `BlockImage` in common Weil coordinates,
`TemperedBlockImageStatement` explains when the smaller tempered
hypothesis gives this ECR1.

The group isomorphism $\alpha$ transports Haar measure and intertwines
the group twists. Let $\chi$ be a locally constant character on the
principal GL group invariant under its twist. Assume an equivalence
$E$ from the inducing representation to the pullback of the principal
representation tensored with $\chi$. For each element $n$ of the inducing
Whittaker subgroup require $\alpha(n)$ in the principal Whittaker subgroup
and the inducing character at $n$ equal to $\chi(\alpha(n))$ times the
principal Whittaker character there. `WeightedPrincipal` tests the ordinary
principal matching relation on $\chi\,(f\circ\alpha^{-1})$.

The descended twist fixes every inducing Whittaker functional and $E$
intertwines it with the specified principal extension. The corresponding
square commutes for **every** intertwining map out of `Z.I`, including
the chosen projection. Every test has a weighted match. Among invertible
intertwiners to the twisted representation, the descended twist is
characterized by equality of its twisted trace with the connected packet
value for all weighted matches.

For nonzero total flip the connected value equals `LeviCycles.single`’s
spectral value at any such match. Given `BlockImage`, an identification
of the endoscopic test space by a homeomorphism, and compatibility of the
weighted matches with the proposed geometric relation, one obtains
`OrderedSingle.Chart` with the transported stable distribution. This
comparison leaves the group and representation identifications, the
principal standard datum and geometric matching as inputs.
