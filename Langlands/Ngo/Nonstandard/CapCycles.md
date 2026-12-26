# Cross products on tensor models of cap actions

The degree shift in the Tate action of Ngô §§7.4.6–7.4.9 involves
cohomological degrees `-1`, `m` and `m - 1`. To extract a pairing of
ordinary cohomology sheaves from a cochain model, one needs the cross
product on the cohomology of two complexes. This internal construction
works for any `i + j = n` in a braided closed monoidal Grothendieck
abelian category with biadditive tensor product. It concerns the ordinary
tensor complex. A derived application requires a suitable comparison
with the derived tensor, for instance using a K-flat model.

For cochain complexes `P` and `K`, `CapCycles.cycles` includes
\(Z^i(P)\otimes Z^j(K)\) in the calculation of degree `n` cocycles
by tensoring the two cycle maps and including bidegree `(i,j)` in the
total complex. The two terms of its differential vanish separately.
A boundary in the first factor gives a boundary in the total complex
using the preceding bidegree `(i-1,j)`. For a boundary in the second
factor use `(i,j-1)` multiplied by \((-1)^i\), so the sign in the
total differential cancels.

Each cohomology object is a cokernel of the differential into cycles.
Tensor preserves these cokernels in each variable. The universal property
of the resulting cokernel of the two boundary maps gives
`CapCycles.product` from \(H^i(P)\otimes H^j(K)\) to
\(H^n(P\otimes K)\). Its representative formula is `product_π`.
The tensor of the two quotient maps is epic, giving the uniqueness test
`ext`. For `product_naturality`, reduce by that test to cycles and use
naturality of the bidegree inclusions under cochain maps in both factors.
