# Integral conjugacy under a central quotient

`HyperspecialDescentStatement` isolates the calculation on points in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Proposition 7.1, pp. 386–387 and Corollary 7.3, p. 387.

Let $\pi:H\to G$ be surjective with central kernel, carrying $L$ onto $K$, and fix $\delta\in L$. Use a homomorphism $\iota:H\to D$ to test geometric conjugacy. `projectedClass` consists of the projections of those $z\in H$ whose images in $D$ are conjugate to $\iota(\delta)$. `projectedCentralizer` is $I=\pi(C_H(\delta))$.

Suppose a homomorphism $v$ kills $L$ and these $z$, and $\ker\pi\cap\ker v\subset L$. In the intended unramified z-extension $v$ records the translations in the central directions, written multiplicatively. Assume the integral conjugacy result upstairs, namely that each such $z$ in $L$ is $L$-conjugate to $\delta$.

Then $I$ centralizes $\gamma=\pi(\delta)$ and $\pi(C_H(\delta)\cap L)=I\cap K$. Every such $z$ above $\gamma$ is $L$-conjugate to $\delta$, the pointwise fibre assertion used for the cohomological kernel. Every member of `projectedClass` in $K$ is $K$-conjugate to $\gamma$. Finally,
$$\{x\in G:x^{-1}\gamma x\in K\}=IK.$$
The last equality uses the image of the upstairs centralizer even when the full centralizer downstairs is larger. Identifying the projected class with stable conjugacy, identifying $I$ with the rational points of the neutral centralizer and constructing integral models are separate geometric steps.
