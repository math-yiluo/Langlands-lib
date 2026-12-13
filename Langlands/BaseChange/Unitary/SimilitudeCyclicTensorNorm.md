# Cyclic norms after coefficient extension

The twisted norm calculation uses the cyclic extension after tensoring it
with a subfield of the division algebra. Flatness embeds the extended
subfield into the extended division algebra. The former is a domain and is
algebraic over a field, hence is a field.

For a number field \(T\) such that \(T\otimes_k L\) is a field, the cyclic
generator extends to a generator over \(T\). Identify \(T\otimes_k\mathbb A_k\)
with \(\mathbb A_T\). Naturality transports the given determinant norm along
this isomorphism. Tensor cancellation over \(T\) identifies the resulting
norm with the norm of an idèle of \(T\otimes_k L\). Since that norm is
principal, `cyclicHasseNorm` provides a rational preimage. This derives the
coefficient version of the Hasse norm theorem used for the norm equations
in the twisted fibre calculation.
