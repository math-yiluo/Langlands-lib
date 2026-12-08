# Finite Hecke comparison on ordinary automorphic cohomology

The global level element `ordinaryLevelHeckeElement` is the product of the
finite double-coset combination and the element obtained by extending the
rational local test with the away-level characteristic function. Its
coefficient function equals the finite convolution test. The equality
`changeCoefficientRing_ordinaryLevelHeckeElement` uses the agreement of the
two maps from the coefficient field to `ℂ` on the double-coset combination.
The rational local test already has the same image under both coefficient
maps.

For an algebraic coefficient \(W\) that is finite-dimensional over \(K\)
and has a given central character, the positive-scalar character summands
of the ambient cohomology vanish except
possibly the one indexed by the inverse of the restricted character.
Inclusion of that summand gives an equivariant linear equivalence with the
full direct sum. The composition of the level and local Hecke actions is the
action of their product. The fixed-vector cohomology equivalence carries
that action to the one induced by the ordinary level Hecke coefficient
intertwiner. The resulting equality uses `LinearMap.trace`, with the usual
trace on finite-dimensional spaces and zero on infinite-dimensional spaces.
