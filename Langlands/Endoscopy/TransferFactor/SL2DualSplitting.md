# Dual splittings and the Tits element of elliptic SL₂

This realizes the splittings and the simple representative used in Langlands
and Shelstad, *On the definition of transfer factors*, §§2.1 and 2.6, for the
rank-one example in §1.1. The normalization is derived from the matrix basis
of `Data.SL2EllipticTorus`.

For the ambient group `ambientSplitting` uses the constant identity section.
The two roots are precisely the two nonzero weights found in `SL2DualRoots`.
For the endoscopic subgroup defined by any index-two subgroup of the Weil
group, `toralSplitting` uses `weylHom`. The kernel over the identity is the
torus, and `eq_one_of_toral` rules out every nonzero root. The section
preserves the torus by acting either trivially or by inversion.

Choose $a$ with $a^2=1/2$ and use `dualRoot a` for both signs. In the basis
$(e,h,2f)$ the product at arguments $1,-1,1$ is the adjoint image of
$$
\begin{pmatrix}1&a\\0&1\end{pmatrix}
\begin{pmatrix}1&0\\-2a&1\end{pmatrix}
\begin{pmatrix}1&a\\0&1\end{pmatrix}.
$$
Since $2a=a^{-1}$ this gives exactly `weyl` by `upper_lower_upper`.
Conjugation by it acts by inversion, in agreement with the coreflection.
The one-letter expression is reduced because the coreflection takes $1$
to $-1$, while the empty word fixes $1$. This proves `pinnedTits`.
