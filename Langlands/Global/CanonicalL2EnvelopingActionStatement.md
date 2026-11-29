# Enveloping derivatives on the canonical adelic quotient

Let \(F\) be a number field and \(G\) an affine, locally finite-type connected
reductive group over \(F\). Use the canonical measure on
\([G]=A_G G(F)\backslash G(\mathbb A_F)\) and the real Lie group structure on
\(G(F_\infty)\) from a smooth relative dimension of \(G\). The Hilbert action
is the restriction of positive right translation on \(L^2([G])\) to the
archimedean factor.

`CanonicalL2EnvelopingActionStatement` takes a smooth vector \(w\) for that
action and an adelic function \(f\) that is continuous, smooth on each
archimedean slice, and fixed on the right by an open finite level. Assume
that \(f\) is left invariant under \(A_G G(F)\) and represents \(w\) almost
everywhere on \([G]\). For each element \(D\) of the complex enveloping
algebra of the archimedean Lie algebra, the function
`actualAdelicEnvelopingAction` applied to \(D\) and \(f\) retains this left
invariance. Its descended function represents
`SmoothVectorEnveloping.envelopingAction` applied to \(D\) and \(w\) almost
everywhere for the same measure.

Getz–Hahn, *An Introduction to Automorphic Representations*
(`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`),
defines the pointwise and representation derivatives from positive right
translation in §4.2, (4.1)–(4.2) and Lemma 4.2.6, printed pp. 106–108
(PDF pp. 121–123). The proof of Theorem 6.6.4, printed p. 172 (PDF p. 186),
uses the realization of smooth vectors as functions in \(L^2([G])\). The
comparison here is derived from that derivative convention. At a real Lie
generator, the common right translates yield the same almost-everywhere
derivative, and left invariance is preserved along each scalar orbit.
Addition, complex scalar multiplication and iteration extend this to every
enveloping derivative.
