# The cohomology kernel and integral conjugacy

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Proposition 7.1 and the proof of Corollary 7.3, pp. 385–387.

Use the hypotheses of `IsGoodIntegralPoint` on $g$ in the integral group $K$ of a reductive model of $G$. Take a closed connected reductive representative $i:I\to G$ of the neutral centralizer. Write $C$ for the full centralizer. In `StableViaNeutral`, a conjugator $a$ over the separable closure carrying $g$ to $y=a^{-1}ga$ is required to satisfy $\sigma(a)a^{-1}\in I$ for every Galois automorphism. This is the connected-centralizer condition on stable conjugacy.

`IntegralConjugacyStatement` gives the following assertions.

* A cochain in $I$ is a coboundary exactly when it becomes a coboundary via an element of $C$. This gives the trivial kernel of $H^1(F,I)\to H^1(F,C)$ on continuous cocycles. The equivalence is stated on arbitrary cochains since the displayed coboundary equations suffice.
* Every integral rational conjugate of a stable conjugate of $g$ is conjugate to $g$ under $K$. Taking the rational conjugator to be the identity recovers the conjugacy assertion of Proposition 7.1.
* The rational transporter $\{x\mid x^{-1}gx\in K\}$ equals $I(F)K$. This is the support identity for the unit integral in Corollary 7.3.

The geometric criterion in `GoodReductionStatement` handles components by testing stability of the coset modulo the neutral centralizer. It also gives the compatible model asserted in Proposition 7.1.
