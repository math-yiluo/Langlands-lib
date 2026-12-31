# Principal germ descent on regular stable rows

In *A stable trace formula III. Proof of the main theorems*, §3, p. 35,
Arthur treats the noncentral case of (3.5) by descent. The surviving
principal contributions are stable, so they vanish on an unstable test.
This module supplies the descent alternative of `TranslatedUnipotent.PrincipalTop`
on common regular arguments from an identity on a stable centralizer slice.
It uses `NoncentralStableGermDescent` and `RegularEquisingularStatement`
as hypotheses in the application to weighted germs.

## The output map and the centres

For a `StableGermSlice` \(W\), `sliceOutput W` sends a lower distribution
\(\delta\) to
\[
  |\ker(\mathrm{projection})|^{-1} W.c^\vee(\delta)
\]
when the split components agree (`W.same`), and to zero otherwise.
Here `projection` is the slice's map of centre quotients and \(W.c^\vee\)
is the transpose for the output slice. This linear map packages exactly
the coefficient and transport in the conclusion of
`NoncentralStableGermDescent`. `sliceOutput_stable` applies `stable_slice_dual`
to the output realization and uses closure under scalars and zero.
It takes a stable distribution supported over the lower centre to the
upper stable dual.

The two lower semisimple fibres contain the respective identities.
In these untwisted spaces each fibre is a singleton, since equality of
parameters gives geometric conjugacy and the identity is central.
Applying `SourceHeight.central_conjugate` on each side gives
`slice_contains_iff`. Containment of the lower Levi centre in the lower
ambient centre is equivalent to \(j(1)=1\) for the Levi chart on points.
This alignment is an explicit condition on the chart.

## Passing to common regular arguments

`principalTop_of_slice` takes a `RegularStablePatch` for the input slice
and convergence of lower common regular evaluations to the ordinary
equisingular filter. `RegularStablePatch.exists_lift` gives one choice of
lower arguments approaching the stable equisingular filter. Eventually
their transposes equal the prescribed upper regular stable rows. Pulling
the assumed slice identity back along these arguments therefore computes
the upper germ on those rows.

When the split components agree, assume alignment of the origins, a
strictly earlier lower triplet and selection of the lower germ \(q\)
by the given germ domain for some lower system. These data give one
`StableSourceDescent`, with `sliceOutput W` as its lift at every index.
The sum over `Unit` reduces to that term. When the components differ
the pulled back identity gives zero, the sum over `Empty`. This case
requires no lower selection or induction step.

`principalTop_of_noncentral` obtains the slice identity from the assumed
noncentral descent statement. In the equal case, prior integral stability
and stable developments on earlier triplets give stability of the selected
lower germ by `prior_stable_germs_of_stability`, using the containment
just proved. The regular equisingularity hypothesis supplies the ordinary
convergence needed for the patch. The elliptic descent data and reduction,
agreement of the two split conditions, proper Levi data, raw orbital
expansion and eventual identification of the upper germ with the stable
weighted combination on the stable equisingular filter remain inputs.
