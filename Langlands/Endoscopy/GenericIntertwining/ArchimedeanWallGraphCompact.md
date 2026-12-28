# Lifting compact-finite sections through closed graphs

This internal step prepares a change of inducing coefficient in the unnormalized wall calculation of AGIKMS v3, Appendix A.6, p. 151. Let $P$ be a parabolic pair, $K$ the maximal compact subgroup, and $a$ a `PrincipalGraph` between two Hilbert representations of the zero Levi. Fix any exponent of $P$.

`PrincipalGraph.extension` is a linear map of the underlying vector spaces. The projection of the graph to the first coordinate is injective, so a linear left inverse followed by the second projection gives a map agreeing with every pair in the graph (`extension_eq`). No condition is imposed on its values outside the graph domain.

For a smooth $K$-finite section $F$, `exists_compact` produces a continuous covariant profile $\psi$ in the second coefficient with $(F(k),\psi(k))$ in the graph for all $k\in K$. The induced Hilbert vector of $\psi$ is $K$-finite.

* Evaluation at the identity sends the finite-dimensional span of compact translates of $F$ onto a space containing all $F(k)$. The covariance of $F$ puts every compact Levi translate of $F(k)$ in this same space, so each $F(k)$ belongs to the graph domain.
* The extension is continuous on this finite-dimensional space. Composing it with $F$ on $K$ gives $\psi$. Invariance of the graph and uniqueness of its second coordinate give covariance of $\psi$.
* For the orbit-span calculation, the map taking a continuous covariant profile to its induced Hilbert vector extends linearly to all functions on $K$. The proof splits the inclusion of continuous functions into all functions and the inclusion of the induced Hilbert subspace into $L^2(K)$. Applying this extension after the pointwise coefficient map sends the compact translates of $F$ to the compact translates of the resulting Hilbert vector. This proves finite dimensionality of the latter span without a global boundedness assumption on either linear extension.
