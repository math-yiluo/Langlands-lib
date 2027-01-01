# Genuine block induction with pure archimedean tests

`KPTraceCoverData.HasPureTameComparison` restricts `HasTameBlockComparison`
from `KPEventualTameSystem` to `KPArchPureKernel` at infinity. At a fixed
finite exceptional set, the splitting data, measures and central labels are
chosen first. For every real label, anti-genuine finite test and pure
archimedean test, one asks for ordinary tests, ordinary labels and a scale
such that the discrepancy of the two traces on all tame Hecke words is a
`KPBlockWordExpansion`. Those choices may depend on the test.

`KPPureBlockComparison` imposes this condition for the systems of genuine
discrete blocks of `KPGenuineBlockSystem`. It uses the same quantifiers over
ranks above one, cover data, invariant measures, orthogonal decompositions,
sufficiently large exceptional sets and tame uniformizers as
`KPGenuineBlockComparison`. The main result is conditional. Assuming
`KPPureBlockComparison`, the theorem `KPPureBlockComparison.induction`
establishes `KPBlockTraceInduction` for these systems.

## Detecting a summand

`KPTraceCoverData.exists_pureTraceTest_pos` refines the argument of
`KPPositiveTraceTest`. On the central label space, take a nonzero vector $y$
in the desired summand fixed outside the exceptional set. The lemma
`exists_kpGenuineLevel_nonzero` gives finite anti-genuine averages with
product $Q$ and an infinite test $\psi$ with $QW(\psi)y\ne0$, where $W$
denotes the integrated archimedean action. The outside projection fixes $y$.
Commutation of the two actions gives $W(\psi)Qy\ne0$ and hence $Qy\ne0$.
Now `exists_kpArchPureKernel_ne_zero` gives a pure $\varphi$ with
$W(\varphi)Qy\ne0$. Reversing the commutation shows that the corresponding
level operator $P$ acts nontrivially on $y$.

`kpGenuineLevelSquare` identifies the test with the same finite averages and
the autocorrelation of $\varphi$ with the extension of $P^*P$ from the label
space. The autocorrelation is pure by `KPArchPureKernel.correlation`.
The square weight lemmas give strictly positive real trace weight on the
prescribed summand and nonnegative real weights throughout the decomposition.
Transport of the coefficient group gives anti-genuineness of each finite test.

## Rank induction

As in `KPGenuineBlockSystem`, rank one uses `rankOneTameSystem_isobaric`.
In higher rank, extend the chosen summand to an orthogonal family. Enlarge the
exceptional set simultaneously for the comparison, the original realization
and the outside-fixed vector supplied by `eventually_outsideFixed`. Use the
positive pure test at the central label of the chosen summand. The comparison
applies to this test, and `KPBlockWordExpansion.of_lower` makes the discrepancy
a proper expansion by strong induction. `tameWordTrace` supplies convergence
and the scalar bounds for the covered expansion. The positive weight then
allows `kpDetectIsobaricParameter` to recover an isobaric realization. Its
Euler factors agree almost everywhere with the original system by restriction
of the uniformizers, so `KPHasIsobaricParameters.of_eventually` finishes the
induction step.
