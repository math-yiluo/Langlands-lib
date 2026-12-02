# Equality of local zeta quotients at a spherical place

`Langlands.Automorphic.DivisionHeckeClass.DivisionMemberSphericalZetaQuotientStatement`
concerns two irreducible summands `T` and `T₁` of `L²([G'])` for `G' = Aˣ`, where `A` is
a central division algebra of degree `n = r + 1` over a number field `E`. At a finite
place `p` the split chart `s` identifies `E_p ⊗[E] A` with `M_n(E_p)`. Both summands have
the same character `χ` of the spherical Hecke algebra for the action
`divisionL2LocalAction hG' p s`. The hypothesis `HasSphericalHeckeCharacterOn` includes
the existence of a nonzero fixed eigenvector.

Fix a unitary nontrivial additive character `ψ` of `E_p` and an additive Haar measure
`meas` on `E_p ⊗[E] A`. Suppose `R`, `R'` and `R₁`, `R₁'` satisfy `IsMemberZetaPair`
for the two summands for these data, with nonzero direct continuations `R` and `R₁`.
Then `R'` is nonzero and for all sufficiently large real `t` the quotients satisfy

\[
\frac{R'(q_p^{-(1-t)})}{R(q_p^{-t})}
= \frac{R'_1(q_p^{-(1-t)})}{R_1(q_p^{-t})} .
\]

The assertion applies to every such pair, including pairs formed using different
Schwartz–Bruhat functions or coefficients for the two summands.

## Mathematical origin

In the restricted tensor product factorization, the local smooth components at `p`
are irreducible admissible representations of `GL_n(E_p)`. The fixed eigenvectors
exhibit both components as spherical with character `χ`. The classification of
spherical representations by the characters of the spherical Hecke algebra identifies
the components. The smooth-at-`p` Hilbert matrix coefficients used in
`memberCoefficients` lie in the span of the matrix coefficients of the smooth
component, since its fixed space for any compact open subgroup is finite dimensional.

The local functional equation of Godement–Jacquet, Theorem 3.3 (4), expresses either
quotient as the same nonzero meromorphic multiplier attached to this component.
Replacing the multiplicative Haar measure in that equation scales the two
zeta integrals by the same constant. Replacing the measure in the Fourier transform
with `meas` scales both quotients by the same nonzero constant. The functional equation
also implies that a nonzero direct continuation has a nonzero dual continuation.
The eventual equality follows by avoiding the finitely many real parameters at which
either rational denominator or direct continuation vanishes.

## Sources

- R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, 1972, Theorem 3.3,
  printed pp. 30–31.
- P. Cartier, *Representations of p-adic groups*, 1979, §§4.2–4.4, printed pp. 148–152.
- J. R. Getz, H. Hahn, *An Introduction to Automorphic Representations*, 2024,
  Theorems 5.3.9 and 5.7.1, printed pp. 141 and 152.
