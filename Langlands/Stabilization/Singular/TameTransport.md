# Rational integral transport for tame automorphisms

`TameTransportStatement` is an auxiliary form of the integral transporter argument of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Proposition 7.1, pp. 385–387. It combines geometric fixed cosets and the integral Lang equation as formulated in `Langlands.Endoscopy.Weighted.GeometricFixedCoset` and `Langlands.Endoscopy.Weighted.UnramifiedUnitLang`.

Over a nonarchimedean local field $F$ of characteristic zero, let $M$ be a reductive integral model of a connected reductive $G$. Let $\alpha$ be an automorphism extending to $M$, of order dividing a positive integer prime to the residue characteristic. Let $i:D\to G$ exhibit the neutral fixed group, with $D$ connected reductive and $i$ a closed subgroup inclusion. Write $j$ for its map on separable closure points and $K^{\rm nr}$ for the integral subgroup over the maximal unramified extension, viewed in $G(F^{\rm sep})$.

There is a reductive integral model $N$ of $D$ with a closed inclusion in $M$ inducing $i$. Both over $F$ and over its maximal unramified extension, its integral subgroup is the preimage of the corresponding integral subgroup of $M$.

For $x\in G(F^{\rm sep})$ satisfying $x^{-1}\alpha(x)\in K^{\rm nr}$, the coset $j(D(F^{\rm sep}))x$ is Galois stable if and only if it contains an element of $M(\mathcal O_F)$. The stability test uses $(\sigma x)x^{-1}$ for every $\sigma$. In the application to integral conjugacy one needs an automorphism whose neutral fixed group agrees with the neutral centralizer and whose defect is integral. This lemma treats the descent once that automorphism is given.
