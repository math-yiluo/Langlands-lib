# Copies of antidiagonal similitude models

`ModelCopy.model` transports a `SimilitudeModel` along a topological ring isomorphism of its multiplier algebra and copies of its coefficient fields. The index type is raised by `ULift`. The coefficient comparison `product` sends each new component to the old one by its local field isomorphism. It is continuous in both directions.

The component involution on `unitary` is the old involution conjugated by the field isomorphisms. At a fixed index `fixedEquiv` identifies the two fixed fields. Invariance of finrank gives the quadratic degree, and `Copy.valuation_eq` carries a uniformizer of the fixed field to a witness for unramifiedness. The matrix of the form is the reversal permutation over each new integer ring. Its entries are zero and one, so conjugation preserves the Hermitian identity.

`product_conjugation` identifies the two coefficient involutions. The new scalar embedding is the composite of the multiplier isomorphism, the original scalar embedding, and the inverse of `product`. This proves closedness, and surjectivity of the multiplier isomorphism gives the fixed coefficient characterization. `product_scalar` records the resulting scalar identity.

This is a change of coordinates derived from `UnramifiedSimilitude` and `LocalField.SmallCopy` for the similitude groups in Clozel (1990), §6.1, pp. 282–285 and the local base change setting of Kottwitz (1986), §4, pp. 249–250. The universe change is specific to the formalization.
