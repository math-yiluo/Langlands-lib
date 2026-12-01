# Independence of the chart assignment

For an abelian scheme over a local Artinian rational algebra, two
compatible assignments for the same reduced morphism give the
same corrected pullback on degree one. Intersect each pair of
target charts to get an affine cover of the target. Its two
refinements to the original cover give the same degree-one map
because the diagonal assignment is a common left inverse and
its refinement map is injective. The two proposed pullbacks
then both factor through the corrected pullback from the degree-one
module of this intersection cover.

This uses functoriality of the corrected pullback constructed from
the local formula in Lan, *Arithmetic compactifications of PEL-type
Shimura varieties*, 14 March 2021 revision, Proposition 2.1.6.4.

The statement `reducedPullbackH1_eq_of_chartChoice` only needs the target to
be an abelian scheme; the source is any smooth separated scheme over the base
with a finite affine cover.
