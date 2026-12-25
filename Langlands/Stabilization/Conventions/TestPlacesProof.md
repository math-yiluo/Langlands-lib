# Proof of the comparison of test places

`Langlands.Stabilization.Conventions.testPlaces` proves
`Langlands.Stabilization.Conventions.TestPlacesStatement`. See
[TestPlaces](TestPlaces.md) for the conventions and sources. The first two
parts of the statement are the theorems `unitAt_iff` and `mwUnitSets_iff` of
this file. The two least-set parts follow from the finiteness results
`sphericalAt_eventually` and `supportedAtLevel_eventually`, also in this file.

## The unit condition at one place

To prove `unitAt_iff`, replace the $v$-coordinate of $x$ by one: multiply $x$
on the left by the inverse of the insertion `ofPlace` of its coordinate
$x_v$. The resulting point $y$ has $y_v=1$ and agrees with $x$ at every other
place. It serves at the same time for $x$ and for both translates $kx$ and
$xk$ by the insertion of $a\in K_v$, since these agree with $x$ away from $v$.
Their $v$-coordinates $ax_v$ and $x_va$ lie in $K_v$ exactly when $x_v$ does,
so the indicator formula gives $f(kx)=f(x)=f(xk)$, which is `sphericalAt`. If
$x_v\notin K_v$ the formula gives $f(x)=0$, so a nonzero value forces
$x_v\in K_v$, which is `supportedAtLevel`.

Conversely, let $y_v=1$ and $y_i=x_i$ for $i\ne v$. If $x_v\notin K_v$, the
support hypothesis gives $f(x)=0$, the value of the indicator. If
$x_v\in K_v$, then $x$ is the product of the insertion of $x_v$ with $y$,
because adelic points are determined by their coordinates (`ext_atPlace`),
and left invariance under the insertion of $K_v$ gives $f(x)=f(y)$.

## Comparison of the sets

A private lemma of this file shows that a set of places contains
`exceptional P` exactly when it contains every infinite place and $P$ holds
at each finite place outside it. Unfolding `allowed` on both sides and
applying this lemma to `exceptional (unitAt K f)` and
`exceptional (sphericalAt K f)` reduces `mwUnitSets_iff` to `unitAt_iff` and
a rearrangement of conjunctions.

## Finiteness of the exceptional sets

`sphericalAt_eventually` pulls the open finite level $L$ back along the
continuous map $\prod_i K_i\to G(\mathbb A_f)$ given by
`IsUniformlyIntegral.compactProductLift` followed by the projection `finite`.
This open neighborhood of one contains a basic open set of the product
topology that restricts only finitely many coordinates $S$. For a finite
place $v$ outside $S$ and $a\in K_v$, the family that is $a$ at $v$ and one
elsewhere lies in that basic set. Its adelic lift is the insertion of $a$,
and the private lemma `finite_single` recovers the insertion from its image
in the finite adeles. Hence the insertion lies in `biStabilizer f`.

For `supportedAtLevel_eventually`, the subgroups `offSubgroup` of points
lying in $K_v$ at every finite place outside a finite set $S$ are open by
`isOpen_offSubgroup` and form a directed cover of the topological support of
$f$, since every point lies in $K_v$ at almost all finite places. Compactness
of the support puts the support in a single member, so $f(x)\ne0$ implies
$x_v\in K_v$ for every finite $v$ outside that set.

A finite-place test that holds at almost all finite places has a finite
exceptional set (private lemma `exceptional_finite`): by
`eventually_place_of_finite`, which accounts for the finitely many infinite
places, almost every place lies outside it. For the third part,
`sphericalAt_eventually` thus shows that `exceptional (sphericalAt K f)` is
in `arthurTestSets K f`, and it lies below every member by the definition of
`allowed`. For the fourth part, an adelic test function is left invariant
under one open finite level by `IsAdelicTestFunction` and right invariant
under another by `IsAdelicSmoothFunction`. Their intersection is an open
level inside the bi-stabilizer, so `sphericalAt_eventually` applies.
`supportedAtLevel_eventually` applies to its compact support, and
`unitAt_iff` combines the two into almost-everywhere validity of `unitAt`.
For finite $R$ the set `R ∪ exceptional (unitAt K f)` is then finite, lies
in `mwUnitSets K f R`, and lies below every member.
