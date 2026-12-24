# Matching the classes and extensions at one added place

This is a specialization of the rearrangement in J. Arthur, *A stable
trace formula I. General expansions*, §10, pp. 139–140. The two sides
of (8.2) in §8, pp. 104–107, enter the rearrangement in different forms.
One comes from transferring the weighted orbital integral of the unit.
The other sums the stable functions over extensions of a Levi datum.

## The transferred integral

`BoundedRow` records a finite support and two functions on the underlying
class set. For a product term the support comes from `transferRow` on the
actual bounded classes at the added places. The second function is the
ordinary orbital integral of the unit in the full group and the weighted
integral for a proper Levi. For the local model the support comes from
`transferFactor_finite`. Both `StableLevel.value_eq` and
`UnramifiedLeviSplitting.transferred_eq_value` express the corresponding
integral as the sum of the entrywise products, as in (8.1).

`Reindex` specifies a bijection of supports preserving each factor
and each orbital value. The proof of `entries_eq` maps the multiset of
all indices of one support to that of the other. Equal entries from
distinct classes retain their multiplicity. This supplies `rows_eq`
for occurrences of a product and identifies the transferred side of
the local model with the value of the representative row.

## The endoscopic expression

`FlagOrbits.LocalExtensions` uses a `LocalModel` of an
`UnramifiedLeviSystem` at a singleton mapping to the added place. It
requires the class correspondence above and a bijection of extensions
with the disjoint union of the extension orbits in `FibreLabels`.
The individual coefficients must agree with the centre ratios, and
the stable function on each transported class must give the integral
of every flag above that orbit. The latter identifies flag integrals
within the orbit by evaluating at its marked point.

`endoscopic_eq` reindexes the finite sum by this disjoint union.
Each inner sum contributes the extension orbit cardinality times
its individual coefficient times the representative stable value.
`FibreLabels.extensionWeight` identifies the first two factors with
the orbit weight. `atPlace` combines the two calculations and carries
the model's `SingleInputs` to the specified place. It requires those
local inputs, including the applicable fundamental lemma and germ
reduction, as well as the geometric identifications described above.
It makes no inference about the fundamental lemma at the original places.
