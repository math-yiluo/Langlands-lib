# Transporters between nearby points of a semisimple slice

Let \(F\) be a complete nontrivially normed field, and let \(R\) be a
finite-dimensional complete normed \(F\)-algebra. Let \(\alpha\) be an
\(F\)-algebra automorphism whose underlying \(F\)-linear map is
semisimple. Its fixed subalgebra \(S\) has the induced norm topology.

For \(u,v\in S\), `sliceIntertwiner` is the continuous \(F\)-linear map
on \(R\) given by \(x\mapsto xu-v\alpha(x)\).
The theorem `exists_sliceIntertwinerNeighborhood` gives a common open
neighborhood of \(1\) in \(S\) such that for every pair \(u,v\) in it,
every solution \(x\in R\) of \(xu=v\alpha(x)\) lies in \(S\).

The proof uses the fixed-space complement from
`exists_semisimpleSliceChart`. At \((u,v)=(1,1)\), the intertwining
operator on this complement is \(1-\alpha\). Its projection to the
complement remains invertible on a product neighborhood by continuity
of the determinant. The intertwining operator preserves the fixed
subalgebra, so the projection of the intertwiner equation forces the
complement component of \(x\) to vanish. For units \(u,v,x\) the
equation reads \(xu\alpha(x)^{-1}=v\), giving the transporter condition
for twisted conjugation on the slice.
