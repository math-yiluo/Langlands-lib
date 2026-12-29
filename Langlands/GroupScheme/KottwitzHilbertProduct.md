# Reciprocity for the relative Hilbert sign

`KottwitzHilbert.product` gives finite support and product one for
`KottwitzHilbert.relative` on any two finite diagonals over a number field.
No nonsingularity or equality of dimensions is assumed. This is the
arithmetic part of the reduction in `KottwitzSignHilbertReduction`.

First apply `KTheory.numberFieldHilbertProduct` with $n=2$ to a single
pair of units. The map `sign` takes a quadratic root of unity to the
corresponding integral unit. Its value cast to the field is the original
root, since the only solutions of $z^2=1$ are $1$ and $-1$. This proves
multiplicativity, so one may apply the map to the product formula, using
the finite support bound for the finitary product. Complex places have
trivial symbol, which leaves only the real places in the infinite product.

For a family of signs indexed by finite and real places, `ProductLaw`
combines the finite support bound with the desired identity. It is
preserved by pointwise multiplication, using the two finite support bounds
to distribute the finitary product. Induction now gives closure under finite
products. Apply this first to the two products over unordered pairs and
then to the cross pairs and repeated pairs defining the correction.
