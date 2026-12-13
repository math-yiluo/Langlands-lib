# Reduction of the Gauss continuation to Whittaker results

`kpRankTwoGaussDirichletContinuation_of_whittaker` derives
`KPRankTwoGaussDirichletContinuationStatement` under the following assumptions.

* The compact-finite forms of Eisenstein continuation, exceptional residue
  and Whittaker continuation hold.
* The rank-two Eisenstein Whittaker product formula holds.
* `GaussCharacterInputs` holds for each allowed additive character and
  nonzero field element. This comprises rational scaling of the Whittaker
  coefficient and the existence of continued complex families for all
  continuous inducing characters.

This reduction implements the argument in §II.3 of Kazhdan and Patterson,
*Metaplectic forms*, p. 134. It uses `gaussAnalyticInputs_of_statements` to
specialize the four global statements at rank two and cover parameter zero,
with the same rational lift and local topologies. A covolume-one measure
is chosen for the Eisenstein continuation. The cover uses the inverse of
the given coefficient character so that the Gauss series has the prescribed
character after the finite expansion.

At each \(s\in\mathbb C\) the proof constructs inducing data for the
norm twist, whose absolute exponent is \(\sigma+\operatorname{Re}s\).
Continuity of its inducing character permits the choice of continued
complex factors. `hasLocalComparison_of_gaussAnalyticInputs` then gives
the two-parameter comparison at this base point. The rebasing theorem
restricts to the norm line and gives a meromorphic function in normal form,
agreement for \(\sigma+\operatorname{Re}s>3/2\), and the simple-pole bound
and necessary character condition for \(\sigma+\operatorname{Re}s>1\).
