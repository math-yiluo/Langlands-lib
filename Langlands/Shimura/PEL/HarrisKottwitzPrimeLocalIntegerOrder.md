# An integer order recovering the prime-local order

The passage between integral and prime-local PEL data uses an integer
order inside the specified \(\mathbb Z_{(p)}\)-order. [K.-W. Lan,
*Arithmetic compactifications of PEL-type Shimura varieties* (2008),
§1.4.3, pp. 159–162](https://www.kwlan.org/articles/cpt-PEL-type-thesis-single.pdf#page=199)

The construction takes the integer span of \(1\) and the given
\(\mathbb Z_{(p)}\)-basis of the prime-local order. An element in the
stabilizer belongs to this span by evaluating its multiplication at \(1\).
The integer order `integerOrder` is the part of the stabilizer whose
image under the positive involution also stabilizes the span. It includes
into the given prime-local order, is finite free over \(\mathbb Z\), and
spans the rational algebra.

For any element of the prime-local order, multiply the generators of
the span by the element and by its involution. The coordinates of the
products in the local basis lie in \(\mathbb Z_{(p)}\). Clearing the
denominators yields one integer prime to \(p\) so that both multiples
preserve the span. This proves
`exists_int_multiple_mem_integerOrder`. Applied to each local basis
member, it gives `integerOrderInclusion_basisLift`, which identifies the
image of a chosen element of the integer order with a unit multiple of
that basis member.
