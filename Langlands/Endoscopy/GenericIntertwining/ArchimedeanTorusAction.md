# The torus action from coordinate block determinants

`TorusAction F σ L z s` tests the action of torus elements on the
Hilbert representation \(\sigma\) of a subgroup \(H\). At every
nonzero signed coordinate of \(L\), some element of \(H\) has matrix
`torus k K (block L i) z` in the frame \(F\) and acts by the scalar
\(s_i\). Here \(z\) is a fixed unit of the coefficient field \(K\).
At \(z=-1\) this gives `BlockAction`. For a split real Weil parameter
with component `component`, `BlockAction.at_j` expresses the test with
`realBlockSign` using the determinants at `RealWeil.j`.

Suppose that \(F\) is faithful, the split centre of \(L\) is the
whole lattice and the split twist fits \(L\). Take a split parameter
\(\varphi\) on a topological group with a chosen element \(w\). In
the preceding test let \(s_i\) be the determinant of the \(i\)-th
block at \(w\). If the matrix of \(g\) is the torus element of
cocharacter \(x\) at \(z\), `TorusAction.on_lattice` gives a lift of
\(g\) to \(H\) acting by
\[
    \varphi.\mathrm{rootValue}(x,w)=\prod_i s_i^{x_i}.
\]
For a reversed cocharacter `Parameter.rootValue_neg` gives the
inverse scalar.

The argument extends the block generation method of
`ArchimedeanAdjointSigns` to arbitrary \(z\). The block determinants
are nonzero by the block multiplication law applied to \(w,w^{-1}\).
They define an additive map into the multiplicative units by
`torusOf`. Cocharacters admitting a lift with the prescribed matrix
and scalar form an additive subgroup. It contains the signed blocks,
which generate the split centre. With full centre each block is a
coordinate axis. Faithfulness identifies the resulting lift with \(g\).
