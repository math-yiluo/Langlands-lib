# The principal stable map on the unstable parabolic kernel

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 28–29 and 34–39, treats the principal term in Proposition 3.1(b)
on the unstable part of \(\mathcal H^0\). Here the top term in (3.5)
is controlled by a sum of subspaces. This keeps the given parabolic
labels and allows the stable and parabolic parts to intersect.

## The two alternatives at a centre

`PrincipalGermRows` consists of the independent `PrincipalExpansion`
at a Levi centre \(D\), with ambient centre \(U\), and a support
condition on its top term \(g\). On regular points sufficiently near
\(D\), the image under \(g\) of the stable regular sum must lie in
\[
  \operatorname{stableDual}(X) +
  (\operatorname{zeroSpace}(T,\mathrm{id}))^\perp.
\]
Here `zeroSpace` is the kernel for all translated parabolic labels.
The annihilator concerns the compact source tests before selection
of a height. No assertion of stability of the entire weighted
integral at the present induction step enters this condition.

* `of_stable` uses `StableGermValues`, as supplied for instance by
  noncentral stable support on a generating slice. The regular
  equisingular statement and `tendsto_sourceStableRow` restrict
  the comparison to the regular sums.
* `of_descent` takes a regular expansion by lifts from strictly
  prior triplets. Prior developments and integral stability give
  stability of their selected germs. Each lift preserves stability
  there, and so does the finite sum.
* `of_elliptic` applies `EllipticUnipotentStableGermSupportStatement`
  at a central translate. It takes the properness, Levi covers,
  induction table, regular descent, elliptic vanishing, equisingular
  and generator hypotheses of that comparison. For the germ
  induction it restricts selection to strictly prior triplets.
  The larger Levi clause on the same triplet is then vacuous.
  The regular support conclusion splits each output into a parabolic
  and a stable distribution. `InductionTable.parabolicFibre_zero`
  puts the first in the annihilator displayed above.

These are implications from the indicated comparison and expansion
data. In particular `of_stable` needs the noncentral support conclusion
as input and `of_elliptic` takes the elliptic support statement as input.

## From the germ to (3.2) and (3.9)

`shalika` evaluates on an unstable test in the parabolic kernel.
Instability kills the stable part and the parabolic restriction kills
the other part. In (3.6), `stable_source_intermediate` combines
prior germ stability and integral stability for a larger Levi.
Every intermediate term therefore vanishes on the test. Only the
stable integral applied to the ordinary Shalika projection survives.

`SourceCentre.principal_germs_of_rows` applies this calculation to
each projected height slice. A stable interpolant at each occupied
centre gives the prescribed values on the singular fibre and,
by the calculation, on nearby regular sums. Surjectivity of the
quotient by the stable kernel gives a compact representative.

`SourceCentre.principal_formula_of_rows` assumes these rows at each
occupied centre, local induction and prior developments, the regular
equisingular statement, principal descent for the indicated family,
surjectivity of the central lift and the compact modification data.
The stable part of the modification factors through the stable
image of the full input and hence vanishes on the restricted domain.
The modified regular row has the required translation law and
support by `CompactRow`. `existsUnique_projected` glues the local
representatives with the correction and uses descent to impose
cuspidality for that family. The realization descends to character
arguments and gives the compact correction formula on the entire
character image. Surjectivity onto that image determines the
weighted integral, and separation by those arguments determines the
cuspidal map.
