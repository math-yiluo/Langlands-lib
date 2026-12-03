# The common upper building

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach*, §9.2.1 and Axiom 4.1.27,
use the same maximal unramified building for a field and its finite unramified
extension. The formal data over the two local fields can use different separable
closures and different apartment constructions. `nonempty_upperBuildingComparison`
identifies their reduced buildings using a valuation-preserving field isomorphism.
The resulting chart isomorphism intertwines the automorphisms over the finite
field by rigidity and compatibility of the rational-point homomorphism with
coefficient conjugation.

`range_equiv_emb` describes the finite-field building inside the common upper
building as the fixed locus of the automorphisms over the finite field.
`exists_embedding` uses the inclusion of fixed loci to factor the base-field
embedding through the finite-field building. Injectivity follows from injectivity
of the base-field embedding, and equivariance follows from the tower identity for
extension of rational points.
