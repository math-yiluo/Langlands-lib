# Galois equivariance on a diagonal support block

Ngô, §7.4.9, uses weights to factor the action of the Tate module through
its abelian quotient on a diagonal support piece. The argument below isolates
the vanishing needed at this step and uses it for Proposition 7.7.4. It does
not require the affine part to act by zero on the total stalk.

Let $T$ be a coefficient module, $A$ the ambient complex and $C$ a retract.
Write $D(t)$ for degree minus one operators on the total stalk of $A$,
linear in $t\in T_{\bar x}$. The predicate `HasLinearCapsOnGerms` asks for
pairings on sections in each ordinary degree computing $D$ at common lifts.
By `exists_common_germs` we may use such a lift for any pair of inputs.
Changing the lift by Galois and applying the same pairing proves
$gD(t)v=D(gt)gv$ on one homogeneous input, then on the total stalk by
additivity.

For perverse coordinates on $C$ and retracts of its perverse cohomology,
`capRowIn` and `capRowOut` include and project a single support row in
ordinary degree $-j$ through the coordinates and both levels of retracts.
Write these maps as $I$ and $P$. They are equivariant by naturality on
total stalks, on rows and under the coordinate maps.

Given a polarized quotient $r:T_{\bar x}\to W$, `KillsAffineBlock` is the
hypothesis $PD(t)I=0$ for $t\in\ker r$. Applying it to a difference makes
$PD(t)I$ independent of the lift of $r(t)$. Suppose that each generator
$w$ of the exterior action has some lift realizing its operation on the
ambient stalk. For this lift, compatibility of the inclusion of $C$ with
the action, the retraction identity and `SupportCapBlock` identify
$PD(t)I$ with the action on the support row. It follows that the identity
holds for every lift. Using the descended action from `PolarizedResidue`
then proves `HasLinearCapsOnGerms.diagonal`. In particular no Galois
compatibility of the chosen lifts is necessary.

`IsSupportSummand.diagonal_specialization` applies this calculation at the
generic point of a support. Semisimplicity follows from the perverse
splitting and exact support hypotheses. An intertwining map from the
local Tate space to the full coefficient fibre induces the quotient
comparison. The fixed split Tate image, a lift at the special point and
the common intermediate extension data then give `HasRowSpecialization`.
The section pairings, lift comparisons, affine vanishing and local data
remain hypotheses in this implication.
