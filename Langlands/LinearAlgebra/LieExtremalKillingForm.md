# Extremal coefficients and the Killing form

`Langlands.Lie.LieExtremalKillingOrthogonalityStatement` gives a bilinear form that detects the coefficient vanishings used for root elements in Platonov and Rapinchuk, *Algebraic Groups and Number Theory*, §6.8, printed pp. 388–390. If `x` is a nonzero extremal element in a finite-dimensional semisimple Lie algebra over a field of characteristic zero, write `[x, [x, y]] = c(y) • x`. Then `c(y) = 0` whenever the Killing pairing of `x` and `y` is zero.

The proof works with any symmetric invariant form that separates points. Invariance makes `ad x` skew-adjoint, so its square is self-adjoint. Evaluating this identity at `y` and at a vector `z` paired nontrivially with `x` gives `c(y) B(x,z) = c(z) B(x,y)`. Cartan's criterion supplies the required separation for the Killing form.

The module also proves that a bracket-preserving semilinear bijection transports the Killing form by its coefficient automorphism. In the transported basis the matrix of the product of two adjoint endomorphisms is obtained by applying the scalar automorphism entrywise. Taking traces gives the claimed formula.
