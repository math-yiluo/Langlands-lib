# Realizing a finite order endomorphism by geometric Frobenius

For a scheme $X$ over a finite field $k$ with structure map $p$ and an endomorphism $f$ of $X$, `RealizesFrobenius p f` means that some $k$-point $y$ with values in $\bar k$ satisfies
\[
y\circ\operatorname{Spec}(\sigma^{n+1})=f\circ y
\]
for some $n\ge 0$, with $\sigma$ geometric Frobenius on $\bar k$. This formulation lets the twisted point argument for comparison of Frobenius traces over extensions, motivated by Ngô §8.8.3, pass from affine algebras to finite étale covers.

Suppose $X$ is integral and locally of finite type over $k$, and $f$ is over $k$ with $f^d=1$ for some $d>0$. For affine $X$, the induced map on global sections is a $k$-algebra automorphism whose $d$-th power is the identity. Apply `exists_geometric_twist` and use naturality of $X\simeq\operatorname{Spec}\Gamma(X)$ to obtain the point and both required equations.

More generally, assume an affine morphism $\pi:X\to S$ satisfies $\pi\circ f=\pi$. Choose an affine open of $S$ containing the image of some point of $X$. Its inverse image $V$ is nonempty, integral, affine and preserved by $f$. Cancel the open immersion to show the restricted endomorphism still has $d$-th power the identity. Composing the point on $V$ with this immersion gives `realizesFrobenius_of_affineHom`.

For a finite étale cover, `deckEnd` sends a deck transformation to the corresponding endomorphism of the total space. This gives `HasTwistedPoint` when the total space is integral, the base is locally of finite type over $k$ and the deck group is finite. In particular `hasTwistedPoint_of_smooth` applies to every connected finite étale cover of a smooth connected scheme over $k$. The Galois category gives finiteness of the automorphism group and connectedness of the underlying scheme. The total space is smooth over $k$ by composition, hence integral by `isIntegral_of_smooth_of_connectedSpace`.
