# Dilation and the characteristic map

`characteristicDilation` proves `CharacteristicDilationStatement` for any
realizations of scalar multiplication and toral dilation satisfying the
specified point formulas. The equality $\chi(tx)=t\cdot\chi(x)$ holds
on arbitrary test schemes, as needed for Ngô §§1.1 and 2.2.3, pp. 9 and 31.
The proof applies `characteristicDilation_of_regularSemisimple` to
`lieRegularSemisimpleProof`.

The Lie algebra coordinate ring is a domain, so `GenericDilation.equivariant`
reduces the problem to a Lie point whose coordinate homomorphism into an
algebraically closed field is injective. The characteristic map is dual to
the inverse Chevalley isomorphism followed by the inclusion of invariants.
The parameter thus also gives an injective homomorphism. The discriminant
is nonzero by `rootDiscriminant_ne_zero_of_goodCharacteristic`, so its
value in this field is a unit.

By `LieRegularSemisimpleStatement` the Lie point is conjugate to a toral
vector. Linearity of the adjoint representation and invariance of the
characteristic map reduce both sides of the identity to this vector.
`IsToralTangent.dilate` computes the effect of scaling the dual number
parameter on every character differential. The characteristic map agrees
with the toral cover on the resulting points, and the two actions of
`ToralDilation` intertwine with that cover.
