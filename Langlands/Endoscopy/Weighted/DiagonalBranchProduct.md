# Products of auxiliary integrals at a common tuple of diagonal sections

`LocalData.standard_of_branchProducts` is a conditional reduction of
Halleck-Dubé, Theorem 16.6. It combines the local tests of §16.4
(Lemmas 16.17 and 16.20–16.22) with the splitting and cancellation
argument and the descent in `DiagonalEquation`. The diagonal pencil and
the formulation for a list of local fields are internal constructions.

## A measured branch

For a tuple of sections and a tame resultant, `MeasuredBranch` records
an auxiliary field in characteristic $p$, its finite unramified quotient
of order prime to $p$, a `Branch`, and the normalized local data
`DecomposedPlace` for the composition of the deck map with the twisting
map. It requires two tests.

* The reduced discriminant on this tuple has order at most one.
* At every integral regular parameter represented by these chart values,
  the original, induced and lower unweighted masses agree and are nonzero.
  This uses `X.character` on the original side and coefficient one in the
  other rows. The scalar may vary with the branch.

For sections satisfying the jet conditions, `MeasuredBranch.parameter`
constructs the unique integral regular parameter using `Branch.evaluation`
and invertibility of the ambient Weyl order. Thus the mass condition is
applied to an actual represented parameter. `MeasuredBranch.factor`
chooses a toral representative and uses `factorOfSimple` with the
transverse moment formula. The degree multiplying the projected height
is the residue degree recorded by the chart.

## The comparison and descent

`BranchProduct` asks for one admissible tuple and a nonempty list of
measured branches for it. For any integral parameter represented by
the twisted expansion of this same tuple, it requires `LocalFactor.Whole`
at every intermediate Levi. The partition retains `none` and removes the
indices of the list, tagged with `some`. The indexing does not assert that
the charts exhaust a curve or that they are pairwise distinct.

Under the prime, chamber, frame and normalization hypotheses of the
standard identity, suppose the comparison is available for every
admissible exponent and prescribed depth above a residue size bound
depending on them. The hypothesis ranges over the unramified stages with
`InfinityCartan`, their normalized diagrams, diagonal models, liftable jets
and all tame resultants. The proof chooses a resultant by invertibility of
the Weyl order on the constant field. Liftability gives the retained
parameter. With the local face models, `LocalFactor.equation` cancels
the auxiliary factors and gives the equation at this parameter.
`standard_of_sections` then descends the resulting section equations.

This reduction assumes the local face models on the stages and the
transverse moment formula on auxiliary fields. It does not establish the
unweighted tests, simultaneous simplicity, or the global comparison
needed to supply `BranchProduct`.
