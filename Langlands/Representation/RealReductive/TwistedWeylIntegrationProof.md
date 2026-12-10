# Weyl integration for twisted conjugation at a compact twisted torus

`Langlands.RealReductive.twistedWeylIntegration` proves
`Langlands.RealReductive.TwistedWeylIntegrationStatement n` for every `n`. It gives the
integration formula on `GL_n(ℂ)` and on `U(n)` for the Haar measures and test functions
in the statement.

## Proof

The Hermitian matrix `J` defines a unit `j` with `j* = j` and `j² = 1`. Right
multiplication by `j` turns the original twisted action for `σ` into twisted
conjugation for inverse adjoint. With `a = δ₀ j`, the norm at `δ₀` is `a²`. The
stabilizer is `U(n) ∩ C_G(a²)`, with Lie algebra the skew-adjoint subspace of the
commutant of `a²`. The stabilizer contains `a`, so right translation by `a` identifies the original
parameter `t δ₀` after multiplication by `j` with the canonical parameter `t a`.

The inverse-adjoint formula is proved in `TwistedWeylCanonical`. It realizes twisted
conjugation as conjugation on the odd component of a matrix group, and uses the
regular local pushforward for conjugation through the extended compact torus.
`twistedConjugacyInK` gives a compact model of the fibre at `a`, and local injectivity
makes this fibre finite. The normalizer determines the size throughout the regular
image. `twistedOrbitProper` ensures compact support of the orbital integrands at
regular parameters. The transverse Jacobian is the absolute characteristic coefficient
on the original Lie algebra. The compatible Haar quotient formula and the two
components of the extension give the whole-group orbital integral with the stated
torus mass and reciprocal parameter count.

To restore the Hermitian involution, the test function is composed with right
multiplication by `j⁻¹`, which preserves Haar measure, and Haar measure on the torus
is invariant under translation by `a`. These translations also preserve the parameter
count by an equivalence of the two sets of conjugate parameters. The twisted linear
operator in the formula agrees after translation. On the full group, the proof
passes between the top subgroup and `GL_n(ℂ)` by a continuous group equivalence,
and between the top Lie subspace and `M_n(ℂ)` by a real linear equivalence, which
preserves the characteristic polynomial. On the compact group, the given pointwise
characterization identifies the operator with the one on the skew-adjoint subspace.
The restricted test function has compact support because the unitary group is compact.

## Sources

Clozel and Labesse use the compact twisted change of variables in the proof of
Théorème A.1.1, *Changement de base pour les représentations cohomologiques de certains
groupes unitaires*, Astérisque 257 (1999), printed p. 121. Their normal Jacobian is
the determinant of `1 − Ad(k ⋊ θ)` on `𝔤/𝔨`, where `𝔤` is the Lie algebra of the
full group and `𝔨` is that of the compact group.
The retained source is `clozel-labesse-1999-appendix-a-unitary-base-change`, SHA-256
`3e5ba5854fd694b2344043845c5aa7bb7e9a5c6af1234fe38c4c30968e3de3e5`.
[Clozel–Labesse, Appendix A](https://www.numdam.org/item/AST_1999__257__119_0.pdf#page=4)

Waldspurger gives the twisted Weyl formula and normalizer multiplicity in
*La formule des traces locale tordue*, arXiv:1205.1100v2, §4.1, printed pp. 102–103.
At a twisted element `γ` his discriminant is the absolute determinant of `1 − Ad(γ)`
on the quotient by the Lie algebra of its twisted centralizer. In this proof that
Lie algebra is `𝔱`, the torus Lie algebra, so the two formulas use `𝔤/𝔱` and
`𝔨/𝔱`, respectively. The retained source is
`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`.
[Waldspurger, §4.1](https://arxiv.org/pdf/1205.1100v2#page=102)
