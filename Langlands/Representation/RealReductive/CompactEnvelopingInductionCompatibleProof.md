# Compatibility of the actions on compact enveloping induction

Enveloping induction proves finite compact orbit spans, continuous
coefficients and the commutator derivative for the adjoint action on
\(U(\mathfrak g_{\mathbb C})\). The scalar orbits are constant and the
generator orbits come from the adjoint action on
\(\mathfrak g_{\mathbb C}\). The orbit span of a product is contained in the
finite-dimensional span of products of the two orbit spans. Expanding one
factor in finitely many coordinates gives continuity and reduces the
derivative to the scalar product rule. The commutator satisfies the
resulting Leibniz identity.

The tensor product of the adjoint action and the coefficient action has
finite orbit spans and continuous coefficients. These pass through the
quotient. The derivative is computed on pure tensors by the bilinear
product rule, then extended by addition. Its two contributions are
\((Za-aZ)\otimes e\) and \(a\otimes Ze\). Balancing leaves \(Za\otimes e\),
the given Lie action. Covariance on pure tensors follows from the
enveloping adjoint preserving multiplication and carrying each Lie
generator to its adjoint translate.

`CompactEnvelopingInduction.inducedModule` packages the compatible actions
as a `GKModule`.
