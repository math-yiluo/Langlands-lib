# Integers under a dense embedding of discretely valued fields

`integers_of_center` identifies the pullback of a valuation from the centre of its restriction to a valuation ring. If an element lies outside the original valuation ring, its inverse belongs to the maximal ideal and has target value strictly below one.

For a dense embedding of the fraction field of a discrete valuation ring into a local field with this induced valuation ring, `integersMap` restricts the embedding to the two integer rings. Divisibility is preserved and reflected, so the extension of a principal ideal contracts to the original ideal. Density gives approximants in the source integer ring, since all field elements sufficiently close to an integer have value at most one. Approximating a target uniformizer by an element of the same value proves `map_maximalIdeal`. Approximating an arbitrary target integer to within the value of a generator of a nonzero ideal proves `surjective_quotient_integersMap`.

This is the approximation argument for the preservation of the ramification index and residue degree in Serre, *Local Fields* (1979), Chapter II, §2 and §3, Theorem 1(ii), printed pp. 27–31.
