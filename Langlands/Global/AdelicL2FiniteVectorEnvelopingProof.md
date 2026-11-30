# Stability under the canonical Hilbert enveloping action

`adelicL2FiniteVectorEnveloping` proves `AdelicL2FiniteVectorEnvelopingStatement`.
Let \(K_\infty\) be the pullback of \(K\) along the archimedean inclusion,
as in the statement. The inclusion of norm-smooth vectors into
\(L^2([G])\) is an injective intertwiner for the restricted
\(K_\infty\)-actions, so by `isFiniteVector_map_iff` it reflects and
preserves orbit-span finiteness. For a real Lie generator \(X\), the
Hilbert derivative satisfies the adjoint covariance
\(R(g)\,dR(X) = dR(\operatorname{Ad}(g)X)\,R(g)\)
(`SmoothVectorEnveloping.apply_lieDerivative_eq`). So the
\(K_\infty\)-orbit of a derivative lies in the image of the
finite-dimensional complexified Lie algebra applied to the original
finite orbit span. The bilinear finite-vector lemma
`isFiniteVector_bilinear_of_covariance` gives finite-dimensionality of
the derivative orbit. Induction on the complex enveloping algebra
(`complexEnveloping_induction`: unit, sums, scalars and left
multiplication by generators) extends this to every operator.

The orthogonal projection onto the given closed invariant subspace
commutes with right translation (`starProjection_canonicalL2RightAction`).
Every finite right translation commutes with every archimedean right
translation by the adelic product formula `factors_commute`
(`ProductSmoothVectors.finite_comm`). By
`SmoothVectorEnveloping.envelopingAction_comm`, both kinds of bounded
operators commute with the enveloping action on smooth vectors. The
projection fixes the original vector, so it also fixes the derivative,
which therefore lies in the subspace. The same argument shows that every
finite translation that fixed the original vector fixes the derivative,
so the original open subgroup of the finite adelic group serves as its
level.

Getz–Hahn, *An Introduction to Automorphic Representations*
(`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`),
Proposition 4.4.7, printed p. 116 (PDF p. 131), states the Lie
stability of smooth finite vectors, and (6.24), printed p. 170 (PDF
p. 184), fixes the finite-vector convention for the product of the
archimedean and finite adelic factors.
