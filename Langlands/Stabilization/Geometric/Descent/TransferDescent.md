# Regular data for descent of extended factors

`RegularData` assembles the inputs for the test function argument in
James Arthur, *A stable trace formula II. Global descent formulas*, §4,
Lemma 4.2, (4.6)–(4.7), pp. 55–57. It is a sufficient set of hypotheses
for comparing transfer rows of two Jordan slices. Existence of this data
for given endoscopic groups and normalizations is a separate question.

The ambient and descendant transfer maps are `M` and `N`. The stable
descendant basis on the Jordan slice and the one used by `N` are linked
by `DerivedChange`. Its label map on the selected derived coordinates
specifies `RegularData.lowerLabel`. The component of the derived source
must be the one used for the endoscopic slice.

The ordinary input consists of elliptic local variation, localization
in a region and realization of the localized ordinary germ by a test on
the chosen descendant component. `RegularFibres` uses the same shrinking
fibres for the two regular sums, with the quotient multiplier and local
central covariance. On the ambient side the regular formula is required
for transfers of admissible tests supported in the region. On the
centralizer side a transferred test must admit a related representative
on the stable descendant that has the regular expansion there and can
be multiplied by the quotient function in the test space. The global
central input is a torus realization of the central character values at
a rational point bounded outside the set of places, with unramified
values there. No equality of singular transfer entries occurs in these
inputs.

`RegularData.eval` takes a stable Jordan decomposition and two matching
ordinary germs in the indicated region and component. Choose transfers
on both sides, and the related representative on the descendant side.
`RegularFibres.singular` compares the stable evaluations, using central
cancellation and the restriction to derived labels. The evaluation rules
of `DerivedChange` and `TestTransfer` give the comparison of the two
extended linear forms, with multiplier the product of the local limits.
