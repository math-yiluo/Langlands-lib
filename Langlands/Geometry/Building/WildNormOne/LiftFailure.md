# A depth gap and the apartment comparison

`LiftFailureStatement` isolates the building argument in the wild norm-one
example of `notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md`.
It is an implication for tori over local fields in universe zero. The field
extension is finite Galois, respects the valuation and has tame ramification
index three.

`HasDepthGap F l T x` requires the torus and affineness hypotheses and
measures one $F$-point in two intrinsic filtrations. Over $F$ it belongs
at exactly the depths $0\le r\le 1/4$. Over $l$ its scalar extension
belongs at depth one. By `minimalCongruentBasePoints` these are membership
conditions over $K=F^{\rm nr}$ and $L=l^{\rm nr}$ after extending scalars.
They use the minimal congruent filtration of Kaletha–Prasad, *Bruhat–Tits
Theory* (2023), Definition B.10.8, with the correction of 1 November 2024,
p. 50.

`HasLiftFailure F l G x` exhibits the data of `TameLiftedGroupsStatement`
for the first conjunct of its comparison. It includes a valid assignment
satisfying unramified descent, the cyclic tower of degree three with scaling
of normalized orders, the action, descent embedding, two comparison tori,
apartment lifts and corresponding points. Both translates are identities.
For all $1/4<r\le1/3$ the extension of $x$ to $K$ belongs to the preimage
of the transported upper subgroup at $3r$ and lies outside the lower
subgroup at $r$. All data are fixed before $r$ is quantified.

The reduction uses that the reduced building of a torus is a point and that
the lifted groups for a commutative group are the torus groups. The inequality
$3r\le1$ then places the upper point in the required subgroup by monotonicity.
This concerns the intrinsic upper depth in the formulation of KP Proposition
12.9.4. It leaves the stability conjunct and the building descent theorem
(KP Theorem 12.9.2) separate. A comparison made entirely over $K$ using the
Weil restriction would instead take depth $r$ for the restricted group over
$K$, which is a different membership condition.
