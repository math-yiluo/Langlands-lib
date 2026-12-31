# The signed twisted norm over an algebraically closed extension

`SignedGeometricNormStatement` concerns a finite extension $E/F$ in characteristic zero, an involutive $F$-automorphism $\sigma$ of $E$ (possibly the identity), and an algebraically closed extension $K/F$ of characteristic zero. Write $\theta$ for `glTwist` in dimension $n$. Use the entire algebra
$$
A=K\otimes_F M_n(E),\qquad j(x)=1\otimes x,
$$
so that the scalar extension $S$ of `signedAdjoint` acts even when $\sigma$ exchanges factors.

There exists a group automorphism $\Theta$ of $A^\times$ satisfying $S(u)=\Theta(u)^{-1}$ on units. Every such automorphism is involutive and intertwines $j$ with the signed twist. If $x,y\in\mathrm{GL}_n(E)$ and the characteristic polynomial of $x\theta(x)$ is separable, then
$$
\exists p\in A^\times,\quad p^{-1}j(x)\Theta(p)=j(y)
\quad\Longleftrightarrow\quad
\operatorname{charpoly}(x\theta(x))=\operatorname{charpoly}(y\theta(y)).
$$
The equality of polynomials is over $E$. The transporter is geometric and need not be rational.

This internal criterion for signed transfer rows comes from the identities in `SignedTraceStatement`, extended to tensors, and the norm conjugacy criterion of `GeometricSquareStatement`. Evaluating at a single embedding $E\to K$ detects equality of the two polynomials. In the other direction, separability gives cyclic bases over $E$ and hence conjugacy of the norm matrices before scalar extension. The criterion does not assert that a given endoscopic point has a match.
