# The exponential graph from two spectral inequalities

`of_spectral_bounds` reduces the bijection to strict bounds on the characteristic roots of each representation differential and of each point matrix minus the identity. The hypotheses also include the factorial estimate and the small norm of the prime $p$.

For a topologically nilpotent vector, `forward_spectral` gives convergence in every representation. `exists_rational_exp` assembles the unique rational point. The scaled power limits imply that the $p^m$-th powers of its matrices tend to the identity. A closed linear embedding of the affine group detects this convergence on rational points, using the embedding of matrix units into matrices.

In the converse direction `inverse_spectral` gives a limit of the scaled power differences in every representation. Apply `exists_tangent_limit` to the sequence of $p^m$-th powers to obtain a single tangent vector realizing all these limits. Uniqueness of limits gives the exponential identities and topological nilpotence. Any other topologically nilpotent exponent has the same differentials by the forward scaled power formula, so tangent extensionality proves uniqueness.
