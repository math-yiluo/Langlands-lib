# Infinitesimal character on the Harris finite part

`harrisFinitePartInfinitesimalCharacter` proves
`HarrisFinitePartInfinitesimalCharacterStatement` for the actual Harris real
similitude group and its \(K_\infty\)-finite part. The scalar-action conclusion
is the infinitesimal-character property discussed by Borel and Wallach in
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition, §§0.2.5 and 0.3.1. Here the proof uses the topological
irreducibility of the Hilbert representation.

Inclusion of the \(K_\infty\)-finite part into the Hilbert space injects each
\(K_\infty\)-intertwiner space into its Hilbert-space counterpart. Admissibility
of the Hilbert representation thus gives admissibility on the finite part.
The \(K_\infty\)-compatibility of the Lie action extends to the enveloping
action by induction on scalars, Lie generators, products and sums. A central
element is fixed by the adjoint action, so its operator on the finite part
commutes with \(K_\infty\). On a nonzero finite part, admissibility supplies an
eigenvector for this operator.

The real matrix splitting and the multiplier embed the group as a closed
subgroup of the units in the product of the matrix algebra at all real places
and \(\mathbb R\). In these coordinates the curve \(\exp(tX)\) is \(C^1\) by
analyticity of the algebra exponential and linearity of the Lie multiplier.
Inversion sends this curve to \(\exp(-tX)\), and moving the curve past a group
element \(g\) replaces \(X\) by \(\operatorname{Ad}(g^{-1})X\).

Write \(T_f\) for the operator obtained by integrating the orbit against a
compactly supported smooth test \(f\) with right Haar measure. Differentiating
along the exponential curves transfers the real Lie action to the test.
Complex linearity and enveloping algebra induction give, for each enveloping
element \(a\) and each \(f\), a test \(k\) such that
\[
T_k(\pi(g)v)
  = T_f\!\left(\pi(g)\,\mathrm{d}\pi(\operatorname{Ad}(g^{-1})a)v\right)
\]
for every group element \(g\) and finite vector \(v\).

For central \(a=z\), the adjoint term is \(z\). If \(x\) is the central
eigenvector with eigenvalue \(c\), the identity gives \(T_k=cT_f\) on the orbit
of \(x\). Its linear span is dense by topological irreducibility, so
the bounded operators agree on the whole Hilbert space. Taking \(g=1\) now
shows that every \(T_f\) vanishes on \(\mathrm{d}\pi(z)v-cv\). The compact tests
separate vectors, giving the scalar action on the finite part. On the zero
finite part the proof takes \(c=0\).
