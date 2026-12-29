# Local signed orbital sums and finite Fourier inversion

This is the connected full centralizer case of the sums in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§5.1–5.2, pp. 379–380 and §5.6, pp. 380–381. The parameter group uses §4.6, p. 379. The inversion formula is a consequence of finite character orthogonality.

Let $F$ be a nonarchimedean local field of characteristic zero, with its valuation and topology, and $K$ an algebraic closure with absolute Galois group $\Gamma$. Let $G$ be connected reductive and $x\in G(F)$ have connected reductive full centralizer $I$. Let $C$ be the rational classes in the geometric conjugacy class, defined using the conjugation action on $G(K)$ with the natural $\Gamma$-action. Let $R$ be the quotient of $\pi_0(Z(\widehat I)^\Gamma)$ by the image of $Z(\widehat G)^\Gamma$, with components in the complex topology. Write $q:Z(\widehat I)^\Gamma\to R$ for the projection.

`localClassWeight` uses classical choice of a weight $W_r$ produced by the locally constant transporter cocycles for a lift of $r$. `LocalSignedSumStatement` asserts that $C$ and $R$ are finite, representatives exist, and for *every* lift $\kappa$ the predicate `IsSingularWeight` is equivalent to equality with $W_{q(\kappa)}$. It also asserts $W_1=1$ and $W_{rs}=W_r W_s$ pointwise.

Choose representatives $y_c$ indexed compatibly with the transporters. Use the rational point topology on $G(F)$, a Borel measurable structure and a common regular two-sided Haar measure $dg$. For each $c$, `ConjugacyMeasures` supplies a regular two-sided Haar measure on the centralizer and a compatible measure on the left quotient. For any complex function $f$ on $G(F)$, `signedLocalTerm` and `localSignedSum` give

$$B_c=e(G_{y_c}^{\circ})\int_{G_{y_c}(F)\backslash G(F)} f(g^{-1} y_c g)\,d\dot g,\qquad
O_r=\sum_{c\in C} W_r(c) B_c.$$

The statement asserts $O_1=\sum_c B_c$ and

$$B_c=|R|^{-1}\sum_{r\in R} W_r(c)^{-1} O_r.$$

The sums use the same representatives and measures throughout. The identities are algebraic for Lean's total integrals. Analytic integrability and transport between choices of measures are separate questions.
