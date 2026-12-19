# Haar normalization of the ordinary tensor action

`kpJointSchemeAssembly` is the product homomorphism from infinite and finite adelic matrices to the adelic scheme points of $\mathrm{GL}_2$. It inverts the composite of the matrix identification and the splitting of adelic matrices, so it is proper and onto.

Let $u$ be `kpJointRootTensor` for a smooth compactly supported infinite kernel $\varphi$ and a compact locally constant finite test $b$. Let $X$ be the integrated `kpJointArchRoot` of $\varphi$ for Haar measure $\beta$ and $T_b$ the finite integrated action for Haar measure $\nu$. Write $s$ for the factor by which the pushforward of $\beta\times\nu$ under the assembly multiplies the standard Haar measure on the scheme points.

The value of $u$ on an assembled pair is the product of its two factors. Applying `ProductAssembly.product_integral` to the canonical right action gives `kpJointRootTensor.action`, namely $T_b X x=s R(u)x$ for every vector $x$. In particular $s$ is independent of both factors. Under compactness of the additive adelic quotient, `kpJointArchSquare.integrated` and `kpJointArchRoot.square` identify the compressed archimedean correlation with $XX^*$. Applying the same identity to $X^*x$ gives `kpJointRootTensor.square`.
