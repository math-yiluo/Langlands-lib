# Descent of holomorphy through an integral square

`normalizedHolomorphic_of_affineRefinement` compares two normalized permutation
operators over a p-adic field. The fine coordinates have the form
\(u(t)_a=t_{f(a)}+b_a\). The source and target comparison maps \(E(t)\) and \(D(t)\)
act through fixed linear maps on the compact charts, and \(D(t)\) is injective.
The standard integrals commute with these maps on a shared convergence chamber.
The normalizing numerators and denominators agree after restricting the fine
parameter along \(u\). Under these hypotheses, fine holomorphy at \(u(s)\) gives
coarse holomorphy at \(s\).

The proof pulls back a regular fine presentation along \(u\) and precomposes its
numerator with \(E(t)\). Its denominator still takes the value of the fine denominator
at \(u(s)\). On the open part of the shared chamber where the normalizing numerator
is nonzero, the integral square and the equalities of normalizing factors put the
pulled-back numerator in the image of \(D(t)\).

The compact-chart continuation lemma extends this image containment, and rational
image descent through \(D(t)\) preserves the denominator. The proof checks the
cleared normalization identity on the same open set by composing with \(D(t)\) and
using its injectivity. Analytic continuation gives the identity for all parameters.
This produces a regular coarse presentation at \(s\), including when its value
there is zero.

This lemma implements the restriction to the embedded segment products in the
first paragraph of Mœglin–Waldspurger's proof of §I.6.3, printed p. 622
(`moeglin-waldspurger-1989-residual-spectrum`), in the Library's rational
presentation and compact-chart models.
