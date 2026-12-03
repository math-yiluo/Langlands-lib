# Riemann forms of complex polarizations and the finite Weil pairing

For an abelian scheme over `Spec ℂ`, `ComplexPolarizationRiemannStatement`
compares the actual polarizations into its constructed dual with the
positive integral Riemann forms on the actual exponential kernel. The
polarization condition is `IsPolarization`, which uses the ample Mumford
presentation. The Riemann forms use the convention `B(x, i x) > 0`.

For a polarization `λ`, periods `v, w`, and a positive integer `n`,
`complexPolarizationWeilValue` evaluates the actual finite Weil pairing at
`exp(v/n)` and `λ(exp(w/n))`. The statement asks for the value
`exp(ε ⋅ 2πi/n) ^ B(v,w)`. The single sign `ε` is common to all objects and
levels. Allowing either sign expresses the choice of convention when
comparing the Poincare pairing with the positive Riemann form. Each choice
gives a compatible system of primitive roots, so the formula gives the
finite inputs for the integral Tate pairing comparison.

The algebraic description is the correspondence between polarizations and
ample integral classes on a complex abelian variety. In J. S. Milne,
*Abelian Varieties* (1986, author revision 2022), §16, Example 16.3,
printed pp. 30–31, the Chern class is the Riemann form precisely for ample
classes. The example compares it with the polarization Weil pairing by
exponentiation, recording the sign convention and citing D. Mumford,
*Abelian Varieties* (1970), §24, p. 237. On the period presentation, the
finite homology-to-torsion map is `v ↦ exp(v/n)`.
Literature ID `milne-abelian-varieties-1986-author-2022`, SHA-256
`bffdf81c57c77420b5454b31270007989d12f332abea62424be15c424079fc7c`.
