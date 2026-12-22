# Simultaneous scalar extension of positive rows

Consider a stable Lie family $L$ and a regular parameter $b$. For each row
of the trivial induction diagram, keep the orbit data and standardize its
measures. `StableLieFamily.rowPeriod` is the product over the rows of two
positive integers for each standardized family at its restricted parameter.
The ordinary class period controls the rational class bijection. The
translation period controls the lattices used in the coset count.

## Realizing the rows

`StableLieFamily.ScalarRows` consists of an integral scalar realization on
every row at the corresponding restriction of a single upper parameter.
The upper families form `ScalarRows.upper` with the same induction diagram.
For an unramified family and invertible ambient Weyl group order in the
separable closure, `scalarRows_nonempty` proves existence at the canonical
parameter lift whenever the degree is one modulo both the order of the
finite Galois quotient and the row period. Each row Weyl group order divides
the ambient order. Apply `LocalLieFamily.scalarRealization_nonempty` on each
standardized row using this divisibility and the commutation of restriction
with parameter lift.

## Descent of the sums

For a positive integer $m$, take unramified stages indexed by $\ell$ whose
degree at all sufficiently large prime indices is $\ell^{2\varphi(m)}$.
Given scalar comparisons between standard local families and divisibility
of $m$ by the lower translation period, `LocalLieFamily.positiveValue_descent`
proves `PrimeDescent` for the positively normalized ordinary value.

For each class, `LocalLieFamily.primeFamily` gives the coset comparison and
discriminant order identity. Together with the residue field cardinality
formula these give descent of the standard unit term. The compact orders of
the corresponding centralizers are congruent modulo $\ell$ by
`ScalarComparison.compactOrder_modEq`. The lower order is positive, so
`PrimeDescent.inv_nat` applies to the reciprocals. Multiplying and using
`positiveTerm_eq_standard` gives descent for this class. Sum over the finite
lower class set and reindex using the class equivalences.

If the row period divides $m$, `StableLieFamily.positiveRow_descent` applies
this computation to every row of any sequence of such simultaneous
realizations. The original lower measures give the same positive values as
the standardized measures by `LieSumData.positiveValue_eq_of_measures`.
