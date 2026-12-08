# Normalized inverse coefficients on `⁰G`

For a Hilbert representation `π`, a vector `x` and a real scalar `d`,
`RealReductiveGroup.normalizedInverseCoefficient` is the function

\[
b(g)=d\langle x,\pi(g^{-1})x\rangle,\qquad g\in{}^0G.
\]

`RealReductiveGroup.IsNormalizedInverseCoefficient` asks that `x` be a unit
`K`-finite vector and `d` be positive. With
`a_y(g) = ⟨x, π(g⁻¹)y⟩`, it asks that
`\overline{a_y} a_z` be integrable for the given measure `μ` and that

\[
d\int_{{}^0G}\overline{a_y(g)}a_z(g)\,d\mu(g)=\langle y,z\rangle
\]

for all vectors `y` and `z`. The inner products are conjugate-linear in
their first argument. For a Borel Haar measure `μ` and an irreducible,
unitary, square-integrable restriction of `π` to `⁰G`, this identity
specifies the formal degree for that restriction. The formula and the
predicate accept any Hilbert action.

The identity is the diagonal specialization of Wallach, *Real Reductive
Groups I* (1988), §1.3.3(2), printed p. 24, after replacing `g` with `g⁻¹`
for a fixed Haar measure on the unimodular group. §1.8.2, printed p. 39,
gives the corresponding orthogonality relation for integration over the
quotient by the full centre. The predicate above integrates on `⁰G` with
the supplied measure `μ`, the same measure used for character pairings
on that subgroup.
