# Traces of the summands of a product-of-fields representation

For a unital representation of a product of fields over \(k\) on a
\(k\)-vector space \(V\), `productFieldSummand` is the image of the idempotent
of one factor \(F_i\). The action of \(F_i\) is unital on the summand.
`productFieldSummandDim` is its `Module.finrank` over \(F_i\), with value
zero by convention in infinite dimension.

When both \(V\) and \(F_i\) are finite-dimensional over \(k\), the \(k\)-linear
trace of an element supported at \(i\) is the summand dimension times the
field trace from \(F_i\) to \(k\). Factoring its action through the summand
and applying trace cyclicity reduces the calculation to scalar multiplication
there. The scalar trace lemma uses a finite extension and a finite-dimensional
vector space over that extension with a compatible scalar tower. A basis of the
extension and a basis over the larger field give a product basis whose
diagonal blocks are copies of the matrix of field multiplication.
