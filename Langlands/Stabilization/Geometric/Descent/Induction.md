# Induction for the elliptic coefficients

James Arthur, *A stable trace formula II*, p. 15, carries the two
assertions of Global Theorem 1 of *A stable trace formula I*, §7, as an
induction hypothesis. Proposition 2.1 on p. 18 gives the two assertions
away from central semisimple parts.

## The two domains

For a fixed family `C` of coefficients and projection `q` to the quotient
by the given central torus, `NoncentralComparison q C` is the conclusion
of Proposition 2.1. `CentralComparison q C` is the remaining case. Both
use the extended sets of §7 and the admissibility predicates at the same
set of places. The equalities compare `aEndEll` with `aEll`. The support
assertions test `bEll` on the complement of `Δell` in `ΔEell` for a
quasi-split group. No change of measures or rescaling of the §7
coordinates occurs in either assertion.

`ellipticComparison_iff` splits the two quantifiers of `EllipticComparison`
according to the respective centrality predicates. In particular,
`NoncentralComparison.reduce` proves that given the noncentral conclusions
the central cases are necessary and sufficient.

## The smaller groups

`StrictlySmaller` compares the Lie dimensions of the derived groups for
every pair of components. In the equal-dimensional case `QuasiSplitCase`
requires a non-quasi-split source and a quasi-split group with a component
isomorphic over the number field to the quasi-split inner form specified
by a `GlobalQuasiSplitTwist` of the source. This uses the convention for
coefficients of a connected component explained on p. 11 of II. An
isomorphism with the base of an auxiliary extension alone gives no such
identification of the auxiliary group.

`inductionStep_wf` proves well-foundedness. Choose one component of each
group and double its derived dimension. Add one when the group is not
quasi-split. The all-component bounds make the choice immaterial to the
strict decrease. The tie at equal dimension is broken by the extra one.

## Scope of the hypothesis

`EllipticCase` bundles the §7 data for a single set of places with the
quotient map whose kernel carries the character. A family `X` specifies
which instances are under consideration. `InductionHypothesis G X`
requires the full `EllipticComparison` only for members whose groups are
smaller in the preceding sense. Membership of each needed instance has
to be proved when applying this hypothesis. In an application to Arthur's
coefficients the family must implement the intended analytic inputs,
normalizations and sufficiently large sets of places. The bundle itself
contains no assertion of comparison or analytic validity.

The formal induction principle `ellipticComparison_of_steps` works for
any such family. With the group as induction variable, it treats all
instances on that group at once. The induction assumptions give the
specified comparisons for each smaller instance. Applying the two
conditional steps and then the domain splitting gives the result.
