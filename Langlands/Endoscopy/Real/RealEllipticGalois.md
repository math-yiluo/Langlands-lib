# Elliptic coordinates and Galois cohomology of points

Let $C$ be a group with an action by $\Gamma=\operatorname{Gal}(\mathbb C/\mathbb R)$ through automorphisms. Suppose $e:T\simeq C$ is an isomorphism from the complex points of the compact elliptic torus such that conjugation $\tau$ acts on $e(u)$ by $e(\sigma(u))$, where $\sigma(u)_i=\overline{u_i}^{-1}$.

`Ordinary.galoisEquiv` identifies [ordinary torus cohomology](RealEllipticOrdinary.md) with the pointed set `TwistedConjugacy.H1` of [Galois cocycles on points](../TwistedConjugacy.md). The hypothesis on $e$ makes the result applicable to a point centralizer equipped with the Galois action inherited from its ambient group.

* `cocycleEquiv` sends $p$ to the cocycle $z$ with $z(1)=1$ and $z(\tau)=e(p)$. These are the only two Galois elements. The cocycle identity at $(\tau,\tau)$ is precisely $p\sigma(p)=1$. Evaluation at $\tau$ followed by $e^{-1}$ gives the inverse.
* `cohomologous_iff` compares $p,q$ by the cochain $e(u)$. At $\tau$, the equation $e(q)=e(u)^{-1}e(p)\tau(e(u))$ reduces in torus coordinates to $q/p=\sigma(u)/u$. At the identity the equation holds for every cochain. This proves equivalence of the two quotient relations.
* The resulting quotient equivalence sends a represented class to the class of the displayed cocycle, and the identity class to `TwistedConjugacy.neutral`.

The argument uses the pointwise definitions of Galois cohomology and Mathlib's classification of real algebra endomorphisms of $\mathbb C$.
