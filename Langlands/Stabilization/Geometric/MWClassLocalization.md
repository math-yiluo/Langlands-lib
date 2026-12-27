# Restriction inside a geometric part

`Langlands.Stabilization.MWClassLocalizationStatement` gives sufficient
conditions for the two `RestrictionFromUnits` witnesses on one common
test at the original set of places \(V\). It concerns the untwisted
comparison of Mœglin and Waldspurger (MW), *Stabilisation de la formule
des traces tordue*, vol. 2, VI.5.1–2, pp. 692–694, and VI.5.5, p. 697
(`moeglin-waldspurger-2016-twisted-stabilization-2`). The ordinary
coordinates are those of Arthur, *A stable trace formula I. General
expansions*, §§1–2 and §7, especially (7.1)–(7.2) and (7.6)
(`arthur-stable-trace-formula-I`). This is a derived finite-sum and
local transfer criterion.

## Which rows to keep

MW VI.5.1 imposes a condition on the Galois discrepancy of a transporter.
An ordinary `Part` uses geometric conjugacy of lifts and can include
more than one MW stable class. Fix a class \(O\) in one inner entry of
`System` and a finite set \(P\) of ordinary parts. Given an MW test
class \(f\), use the ordinary test \(s=\mathrm{raw}(f)\) and a cutoff
test \(t=\mathrm{cut}(s)\). The two functions are arbitrary maps on the
indicated spaces. `System.ClassLocalization` requires the following
coordinate identities.

* `label` assigns to each ordinary semisimple index either one of the
  rational classes in \(O\) or no label. For each rational class \(C\),
  `rational` expands the input `coeff` on \(f\) as the sum of
  \(a^G(\gamma)A_\gamma(s)\) on the invariant support in \(P\) labelled
  \(C\). Here \(A_\gamma\) is the ordinary invariant basis vector.
  On that support `retain` requires \(A_\gamma(t)=A_\gamma(s)\) for
  every labelled row and \(A_\gamma(t)=0\) for the others.
* A bijection \(\sigma\) identifies all proper data and preserves the
  rational weights. For each datum \(j\), `original` maps arbitrary
  child test classes \(g\) linearly to auxiliary tests \(u_j(g)\).
  `localize` is a linear endomorphism \(L_j\) there. On proper pairs
  `lowerLabel` selects a corresponding endoscopic class \(B\) over
  \(O\) or gives no label. `childExpansion` gives \(SA^{G'_j}(B,g)\)
  as the sum over the rows labelled \(B\) in the finite supports of
  `lowerFibre` over \(P\). Each summand is the lower coefficient
  times `auxiliaryAt` on \(u_j(g)\), with value zero at data other
  than \(\sigma j\). The weight is applied later in the recursion.
  `lowerRetain` imposes the analogous retention and vanishing on
  \(L_j u_j(g)\). The only stable expansions here are for the
  children, of strictly smaller derived dimension by `Term.smaller`.

## Regular transfer

Take \(g\) to be `lowerTest`, the chosen lift of the transfer of \(f\).
`AuxiliaryTransfer.CutRows` uses one realized entry at \(V\). It requires
finite-stage source tests \(x,x'\) restricting to \(s,t\), and target
tests \(y,y'\) restricting to \(u_j(g),L_j u_j(g)\) modulo the stable
kernel. For every product of regular rows \(r\), write \(B_r\) for the
target orbital evaluation and \(D_r\) for the source transfer row. The
inputs are
\[
 B_r(y)=D_r(x),\qquad
 B_r(y')=a_r B_r(y),\qquad D_r(x')=a_r D_r(x)
\]
for some complex scalar \(a_r\) depending on the row and the tests.
The product uses the single joint infinite block and the finite blocks
of \(V\). The scalar may vanish. These equations give matching on the
cutoff pair without dividing by any orbital value.

## Simultaneous conclusion and scope

For a number field, two inner entries and heterogeneously equal MW
classes, use two ordinary coefficient families with common group,
central data, places, test space, \(P\) and cutoff. Their invariant
and endoscopic bases may differ. The raw maps agree on equal MW test
classes. Given the above inputs on both sides, for each equal pair
of test classes there is a common \(t\) giving both
`RestrictionFromUnits` witnesses. Thus the invariant block evaluations,
the lower identities for every child test, and the transfer lifts hold
simultaneously. There are no added places and no new proper data.

The criterion uses labels through their expansion and retention
identities. It does not construct a correspondence of rational classes
or cutoff operators from the group. An application requires compatible
ordinary and auxiliary coordinates, bases adapted to these identities,
and the regular multiplier laws. In particular an arbitrary partition
of a geometric part gives no reason for the transfer laws to hold.
The conclusion concerns the restriction step alone.
