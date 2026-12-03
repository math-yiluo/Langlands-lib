# The two factors of a uniform covered cuspidal induction

Let the inducing object `A` on the uniform covered Levi be irreducible and
quasicuspidal. Assume the relative geometric lemma and Jacquet transitivity,
and a length-two filtration of the full uniform Jacquet module of the induction
with grades equivalent, up to permutation, to `A` and an inequivalent irreducible
object `A'`. For any nonzero proper invariant subspace of the induction, uniform
Jacquet detection gives nonzero Jacquet modules for the subspace and its quotient.
The length bound and exactness give length one both before and after restriction.

`kpLeviJacquetEquivOfNonzero` applies normalized first adjunction to the inclusion
into the induction. Under the irreducibility hypotheses on its source and target,
the resulting nonzero map identifies the Jacquet module of the subspace with `A`.
Jordan–Hölder comparison identifies the Jacquet module of the quotient with `A'`.
These are the rank-one constituent calculations used in the adjacent reductions
of Kaplan–Lapid–Zou, Proposition 7.2, and Lapid–Mínguez, Appendix A.

The auxiliary theorem `kpLeviSelfJacquet_two_factor_filtration` supplies the two
grades from the covered cuspidal geometric lemma when the stated transporter
tests give exactly two classes. Its grades are the inducing object and its Weyl
conjugate. They are nonzero if the inducing object is nonzero.
