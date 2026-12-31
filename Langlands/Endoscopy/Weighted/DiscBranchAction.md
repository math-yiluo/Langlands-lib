# Principal translations in the closed-disc coordinates of a geometric cut

Use the setting of `DiscBranchCharts.coordinates`, with `X` integral,
separated and topologically Noetherian, smooth of relative dimension one
over an algebraically closed field. The acting group is smooth affine, the
invariant morphism affine, and the commutative stabilizer band affine, flat
and locally of finite presentation. Use the gerbe presentation on `O`, the
inverse-image inclusion for `rs` and regularity on the complement of the
finite closed marks as in that construction. Fix the frames and branch
charts there.

`MatchesPrincipal` relates a centralizer adele `j` to a rational centralizer
point `g`. On each closed disc the embedded component of `j` must come from a
centralizer loop representing the principal Picard label of `g`. Given this
condition, `coordinates_translate` takes translation by `j` to the principal
pair action of `g`. Indeed, at each mark the chart's translation law gives
the section action of the marked label. At each unmarked point the
translation law gives multiplication by the corresponding principal label,
which `awayPart_apply` identifies with the component of the away factor.
`pairEquiv_translate` assembles these identities.

`pairCut` tests the Higgs object assembled from the marked tuple and the
torsor realizing the away classes. Given a geometric cut on adelic cosets,
`MatchesCut` requires that a coset be retained exactly when it is integral
and its coordinates satisfy `pairCut`. The restriction `retainedEquiv`
then identifies the retained cosets with `RetainedPairs` by `cutPairEquiv`.
For the principal action on retained pairs assume also that the object
property is closed under isomorphisms and that there is a regular torus chart
on `rs` with the prescribed surjective covers. For a principal element
matching `g`, `retainedEquiv_translate` is the translation identity above
on underlying pairs, lifted by subtype extensionality.
