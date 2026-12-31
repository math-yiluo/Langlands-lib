# Partner moves at all rational positions and depths

`facetPairedMoveAll` proves `FacetPairedMoveAllStatement`. Under the
Waldspurger good prime and rank bounds, take charts normalized by the same
words and realizing the same transport $t$. The paired transporters in the
subsystem charts give conjugators in the ambient groups via the restriction
maps. Both recharted apartments realize $s$. Suppose $v$ and $w$ satisfy
the respective position equations for $t$ and $s$, and let $m$ be a rational
move in the first field from the original chart at $v$ to the rechart at $w$.
The proof keeps $m$ and constructs a partner whose inverse has the matching
leading action in every rational depth.

## Adjusting the two positions

The two ambient conjugators are fixed over the respective tame fields, since
composition with the restriction maps commutes with the Galois action. In
each field `Move.exists_matrixGrid` gives a positive denominator prime to
the residue characteristic for the forward and inverse matrices and verifies
tameness of the transport shifts. Multiplying the two denominators gives one
grid for both fields.

`Move.exists_approximation` uses $m$ to find tame positions $x,y$ satisfying
the same position equations. The adjustments in both directions respect the
grid and agree on the displacements along every link. The displacement on
restricted rational characters is unchanged. `Move.Approximation.transfer`
gives the same approximation in the second field, using the realization of
$t$ in both fields. In each field `Move.Approximation.carries_iff` now
identifies the rational moves at $x,y$ with those at $v,w$.

## Matching at the original depths

Apply `facetPairedMove` at $x,y$ using $m$ as the existence witness. Its two
moves $n,n'$ match on inverse leading terms at every tame depth there. They
also carry $v$ to $w$ in their respective charts. For each of them take the
inverse link from `Move.MatrixGrid.links` at $v,w$. With these links and the
reverse adjustment, `Move.inverse_transfer` gives the comparison at $v,w$
in every rational depth. In detail, an input block with displacement $q$
from $w$ to $y$ contributes to the leading term only in output blocks with
the same displacement from $v$ to $x$, where displacement means old value
minus new value. Comparison on this part uses adjusted depth $d-q$ if it is
tame. Otherwise the adjusted output leading terms vanish by tameness of $x$.
The moves stay fixed throughout this argument.

## Keeping the original move

`Move.prescribed` uses `Chart.CarriesTo.right_iff` to put $m^{-1}n$ in the
full fixer at $v$. When all root values of $v$ are tame, `tameCommonModel`
and `Chart.Coordinates.exists_matches_of_reductions` give a matching fixer
$z$ in the second field. When a root has non-tame value, `nonTameImage`
gives such a $z$ directly. In both cases the actions of $m^{-1}n$ and $z$
match at every depth. The partner $n'z^{-1}$ still carries the original
positions. Applying the matching fixer actions after the inverse actions
of $n,n'$ gives the desired pair of inverse actions, since
$(m^{-1}n)n^{-1}=m^{-1}$ and $z(n')^{-1}=(n'z^{-1})^{-1}$.
