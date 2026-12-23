# Comparing products and flags before induction

In J. Arthur, *A stable trace formula I. General expansions*, §10,
pp. 139–140, the Levi rearrangement compares occurrences of the same
source in the expansion of a product and in the sum over endoscopic
groups. `IdentityAuxiliaries.Comparison` separates three comparisons
used to obtain `IdentityAuxiliaries.Transport` for the identity part.

* At the enlarged set, `Sources.Aligned` relates the chosen source
  labels. Once the sources are stable, `Sources.Aligned.coefficients`
  applies coefficient recursion to give the same stable coefficient on
  the representative and on each product and flag over it.
* At the extra place, `StableLevel.rowEntries` records the transfer
  factor and orbital value for every class in the support of the row in
  (8.1). This multiset retains repeated pairs. Summing their products
  recovers the transferred integral, by `transferredIntegral_unit` in
  the full group and by definition in a proper Levi. Thus equality of
  the multisets suffices for the products. For flags the input is
  equality of the stable integrals over each extension. `AtPlace`
  identifies the representative values with the two local expressions.
* At the original places, `MatchesTerms` compares the uninduced
  evaluations on tests and their constant terms. For every test there
  must be one choice of matched tests and constant terms working for
  all the occurrences. The comparisons give equal evaluations of the
  images by `ConstantTerms.image_eval` and `Matched.flag_eval`.
  An omitted product with no ramified presentation must have vanishing
  evaluation, as must an omitted flag with nonzero local integral.

`Comparison.transport` combines these arguments using the value at
the product representative as common distribution value. This is a
sufficient criterion. It takes the orbit enumeration, fibre weights,
local identifications and test compatibility as inputs and makes no
assertion that these choices exist for every group.
