# Geometric Levi chambers from matrix power tests

`LeviCoordinates.MatrixChamberStatement` connects the power tests of
`Langlands.Group.GL.WeightChamber` and `Langlands.Group.GL.WeightRay` to
the geometric chambers of `LeviChamber`. This is an internal criterion
for studying corresponding central translations, as in Xu, *On the
cuspidal support of discrete series for p-adic quasisplit Sp(N) and
SO(N)*, Appendix C. Xu compares character values under such translations.
The matrix tests and geometric transporter conclusions here are derived
conditions for the study of orbital integrals.

## Coordinates

Fix twisted Levi coordinates \(L\) for affine groups \(M,G\) over a field
\(F\) equipped with a topology. Write \(J\) for the geometric inclusion of
the twisted Levi space. The geometric group map is the homomorphism
without the shift of the origin. A `WeightMatrices` family consists of
representations \(\rho_i\) on geometric group points and functions \(V_i\)
on the geometric twisted space with values in \(\mathrm{GL}_n(K)\) over a
normed field. The conditions are

* \(V_i(p^x)=\rho_i(x)^{-1}V_i(p)\rho_i(x)\) for twisted conjugation.
* An element lies in the geometric Levi group image exactly when all its
  matrices \(\rho_i(x)\) are block diagonal for the given block shape.

Thus one can test ordinary conjugation by a representation, or use the
matrix of \(p\theta(p)\) when the twist is involutive. The statement
requires the specified coordinates and their identities as hypotheses.

Choose a scale \(\pi\) with \(0<\|\pi\|<1\) and strictly decreasing
integral block weights \(w\) in \([-b,b]\), with \(b\geq 0\). If there
are blocks, the first and last weights must be \(b\) and \(-b\).
`WeightMatrices.chamber` requires every \(V_i(Jm)\) to pass both
`WeightChamber` power tests for these data.

## Conclusions

The condition `descends` allows a Galois action on \(m\) to replace a
matrix coordinate by another coordinate, apply a topological field
embedding of \(K\) fixing \(\pi\), and conjugate by a block diagonal
matrix. The choices may depend on the Galois element and the coordinate.
Under this condition the chamber is Galois stable, stable under twisted
Levi conjugation, and every geometric ambient transporter between its
images belongs to the geometric Levi group image.

The following conclusions use the matrix hypotheses and weights alone.
Powers of each matrix at a chamber point contract the block upper
unipotent subgroup. When all matrices are diagonal, membership is
equivalent to each diagonal entry lying in `NormBand` for the weight of
its position, in every coordinate.

If \(p\) enters the chamber up to geometric twisted conjugation, there is
one \(x\) such that every \(g\) putting \(V_i(p)\) in the matrix chamber
by \(g^{-1}V_i(p)g\) satisfies
\(\rho_i(x)^{-1}g\in\mathrm{GL}_{B}(K)\), the block diagonal subgroup.
For each diagonal \(V_i(p)\) some permutation assigns its entries to the
prescribed bands. The permutation may depend on \(i\). Its existence
alone does not assert that a group element realizes the assignment.

For a finite family take a set \(S\) of geometric Levi points whose
matrix images \(V_i(JS)\) are compact and block diagonal. Suppose maps
\(a_k\) on the Levi act on these images by left multiplication by the
\(k\)-th power of the block scalar with entries \(\pi^{2w_j}\). Then
for all sufficiently large \(k\), the whole image \(a_k(S)\) lies in
the chamber at scale \(\pi^k\).
