# Field maps on the Steinberg presentation and its type A kernel

A field homomorphism sends a root generator with parameter \(t\)
to the root generator with the mapped parameter. It preserves
the additive relation and the integral-coefficient polynomials in
the Chevalley commutator relation. In rank one it preserves the
Weyl word, negative powers of unit parameters, and the rank-one
conjugation relation. These identities define `SteinbergGroup.fieldMap`
by evaluation in the target presentation. This map also carries
the torus-defect word to the torus-defect word on the mapped units.

For the standard type A generators, scalar extension of matrices
sends each transvection to the same transvection with mapped
parameter. The Steinberg projection therefore commutes with the
field homomorphism, and `typeASteinbergKernelMap` is the induced
map on the kernels. Its torus-defect formula uses the
actual elements of these kernels.

The presentation is that of Steinberg, *Lectures on Chevalley
Groups*, Chapter 6, Theorem 8, printed pp. 43–45 (PDF pp. 56–58):
relations (A) and (B) in rank at least two, (A) and (B′) in rank one.
The homomorphisms on root parameters constructed here are derived;
they do not appear in the sources. Their intended application is to
the embedding of a global field in its completions, with which
Kazhdan and Patterson, *Metaplectic forms*, §0.2, printed pp. 49–50
(PDF pp. 16–17), begin their construction of the restricted
extension from the local covers.
[DOI 10.1090/ulect/066](https://doi.org/10.1090/ulect/066),
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
