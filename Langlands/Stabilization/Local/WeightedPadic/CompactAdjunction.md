# Compact Hermitian adjunction

`StandardChart.CompactAdjunctionStatement` concerns two continued standard operators
in opposite directions between parabolics with the same dynamic Levi. The parabolics
admit Iwasawa decompositions with the same compact open subgroup. The inducing
representation is irreducible and admissible and carries an invariant positive
Hermitian form. Use this form and the compact probability measure to pair vectors
in each compact picture, with conjugate linearity in the first argument.

Write $J_z$ for the forward operator and $O_z$ for the reverse operator. There
are a nonzero complex number $k$ and a nonzero regular function $a$ on the
unramified parameter torus such that, at every unitary parameter $z$ with
$a(z)\ne 0$, both operators are regular and

$$
\langle O_z y,x\rangle = k \,\langle y,J_z x\rangle
$$

for every pair of compact vectors $x,y$ in the source and target of $J_z$.

This is an internal comparison for the study of return operators. Its point is
the independence of $k$ from the parameter, suggested by the constant
coefficients in `HermitianTestsStatement` and the compact norm similitude in
`Langlands.Representation.Plancherel.ActualCommonLeviCompactNorm`.
