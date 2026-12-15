# Fibres of the regular triple index

For a supported away double coset, `fixedPointRegularFibre` is the subtype of
geometric correspondence fixed points with a given regular elliptic index.
`fixedPointRegularFibreEquiv` keeps the underlying point and replaces the index
equality by equivalence of the CM triple and the chosen representative. It uses
`fixedPointRegularIndex_eq_iff` with the equality reversed.

Assume the geometric fixed point type is finite. Then
`fixedPointSum_eq_fibreCard` proves finite support of the products of fibre
cardinalities and rational characters, and identifies their sum with the
embedded normalized correspondence trace. The result concerns one label and
does not assume that the entire set of regular classes is finite.

The proof applies `fixedPointSum_eq_regularIndex` to express the trace as a
sum of values of the character at the assigned indices. Outside the finite
image of the index map the fibres are empty. Within the image,
`Finset.sum_fiberwise_of_maps_to'` groups points of equal index and the
constant sum on each fibre gives the claimed cardinality factor. Finiteness of
the geometric fixed point type and the arithmetic calculation of each fibre
cardinality are separate inputs to a point count using this formula.
