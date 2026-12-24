# Comparing three spaces of elliptic test functions

Let $E/F$ be quadratic with $F$ nontrivially normed of characteristic zero and with proper metric. Write $T=E^1$ and $h(y)=y/\bar y$. Use the [root cover](CoverTopology.md) $\widetilde T$ and the [auxiliary comparison](Auxiliary.md) with a locally constant character $\rho$ of $E^\times$. In the totally disconnected case continuity suffices by [AuxiliaryTopology](AuxiliaryTopology.md). We use the SL₂ coordinates of Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37, and specialize the comparison of functions of his *Covers of reductive groups and functoriality*, Proposition 4.5.1, Remark 4.5.2 and §4.7.

`genuineTests` consists of genuine functions on the pullback which are locally constant and compactly supported. `auxiliaryTests` consists of locally constant functions on $E^\times$ satisfying $a(yu)=a(y)\rho(u)$ for $u\in F^\times$. This scalar rule is the inverse central character convention with $\lambda_1=(\rho|_{F^\times})^{-1}$. Support is compact modulo scalars by the compact set of representatives. Moreover the image of the nonzero locus under $h$ is itself compact. Indeed, the locus is closed by local constancy and saturated by the scalar rule. Its image is therefore closed by the quotient property, and $T$ is compact.

Assume `LocalClasses d` for the genuine side. There are linear equivalences from the Schwartz–Bruhat space of $T$ to these spaces given by
\[
 G(p)=g(\pi p)\,\epsilon(p),\qquad a(y)=g(h(y))\rho(y),
\]
where $\epsilon$ is `liftSign` and $\pi$ is the cover projection. The second equivalence alone does not require the local class count. The proofs restrict the algebraic equivalences using preservation and reflection of local constancy and compactness of $T$ and $\widetilde T$. The direct equivalence `testComparison` sends $G$ to $a$, and $a(y)=G(p)\mu(y,p)$ for every pair with $h(y)=\pi p$, where $\mu$ is `auxiliaryMu`.

Finally, `testComparison_even_iff` identifies the conditions
\[
  G(p^{-1})=G(p),\qquad a(y^{-1})\rho(y)^2=a(y).
\]
Both are equivalent to $g\in$ `evenTests d`. Substitute the two lift formulas, use $\epsilon^2=1$, cancel the nonzero characters and use surjectivity of the projections. The square on the auxiliary side accounts for inversion of the twisting character.
