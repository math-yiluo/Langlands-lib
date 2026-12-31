# Extending the induction identity across ordinary diagonal blocks

`TraceImage.inductionExtension` proves `TraceImage.InductionExtensionStatement`.
The argument combines the ordinary diagonal resolution used in
`Generation.irreducibleSpan` with the section formulas in `Induces`.
The point of resolving the two representations together is to evaluate an
arbitrary linear map `I` specified only on irreducible inducing traces.

Fix the parameter $s$. Admissibility and the invariant positive form of the
inducing representation give semisimplicity by `admissibleUnitarySemisimplicity`.
Finite length allows `exists_irreducible_diagonal_resolution` to write the
identity as a finite sum of composites $j q$ through irreducible subrepresentations
$B$, where $j$ is inclusion. The operator $q A j$ on each $B$ intertwines a
character twist with the transport by the twisting automorphism. Both are
irreducible, so this operator is zero or invertible.

For each summand we construct ordinary intertwiners $J,p$ on the induced side
through an admissible representation, with $Jp$ acting pointwise as $jq$ on
sections at $s$. Indeed an ordinary intertwiner acts on sections by composition,
which preserves local constancy and covariance and commutes with right translation.
The compact realizations transport this operation to the fixed spaces at zero.

* In the invertible case, `Generation.Diagonal.normalize` supplies a nonzero
  scalar $c$ making $c q A j$ unitary for the restricted form. Temperedness
  descends along the inclusion. Apply `twistedInduction` to this irreducible
  pair and lift $j,q$ separately. The formula in `Induces` with both group
  arguments equal to the identity evaluates the origin operator at all points
  of the form $j_Q(1)y$ in the twisted chart. Those points exhaust the chart.
  The two scalar factors agree, so the new origin operator is $c p A_s J$,
  with $A_s$ the original induced origin. Apply `IsInduction` and cancel $c$
  by linearity of twisted distributions, parameter multiplication and `I`.
* If $q A j=0$, lift $jq$ to an endomorphism $T$. The same evaluation gives
  $T A_s T=0$. Factor $T=Jp$ through its range, admissible by inclusion.
  Since $J$ is injective and $p$ surjective, $p A_s J=0$. Both distributions
  for this summand vanish.

Evaluation on sections gives $\sum Jp=1$ from $\sum jq=1$. Apply
`twistedDistribution_eq_sum_diagonal` on both sides. On the inducing side,
`TraceOrbitReduction.traceAt_apply` writes the parameter twist as the dual of
multiplication of tests by the phase. This linear operator and `I` distribute
over the sum, giving the desired identity from the block comparisons.
