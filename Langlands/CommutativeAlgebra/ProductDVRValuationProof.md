# Normalized valuations and connected components

`Langlands.CommutativeAlgebra.productDVRValuation` proves
`ProductDVRValuationStatement`.

The spectrum of the finite product is the topological disjoint union of the
factor spectra. Its continuous projection to the discrete index set descends
to connected components. The inverse sends a label to the component of the
zero prime of that factor. Each factor is a domain, so its spectrum is
irreducible and maps to just one component. The homeomorphism used here is
induced by the given ring equivalence, so this identification holds for the
stated pullbacks of all primes.

Choose an irreducible element in each discrete valuation ring. A nonzero
field element is an integral unit times an integral power of this element.
If two exponents differ, cancellation of the smaller power expresses a unit
as a unit times a strictly positive power of the irreducible, a contradiction.
Uniqueness gives additivity of the exponents under multiplication. Transport
the tuple of exponents along the component bijection.

Any function on components is attained by lifting the corresponding tuple of
powers to a unit of the original ring of fractions. Exponents zero give a
tuple of integral units, which likewise lifts to a unit in the original ring
of integers. Compatibility of the equivalences with the ring map identifies
its image with the given unit. Conversely, each integral unit gives exponent
zero in each factor.
