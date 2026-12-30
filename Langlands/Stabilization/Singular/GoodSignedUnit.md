# Signed orbital sums at a good integral point

This is a consequence of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Proposition 7.1 and §§7.2–7.3, pp. 385–387, applied to the local sums of §§5.1–5.2, pp. 379–380 and §5.6, pp. 380–381 with the parameters of §4.6, p. 379.

Let $F$ be a nonarchimedean local field of characteristic zero with its valuation and topology, $G$ connected reductive over $F$, $N$ a reductive model over the valuation ring and $K=N(\mathcal O_F)$. Let $x\in K$ be semisimple with connected reductive full centralizer $I$. As in `IsGoodIntegralPoint`, take a closed split torus over the separable closure containing $x$ on which every root value at $x$ is $1$ or differs from $1$ by an element of norm one.

Use the natural absolute Galois action over the algebraic closure and choose representatives $y_d$ of the rational classes in the geometric conjugacy class, indexed compatibly with the transporters. Use the quotient of $\pi_0(Z(\widehat I)^\Gamma)$ by the image of $Z(\widehat G)^\Gamma$ as in `LocalSignedSum`. `GoodSignedUnitStatement` asserts that exactly one index $c$ has $y_c$ rationally conjugate to $x$. Both centralizer signs at $x$ and $y_c$ are one, and every parameter has weight one at $c$.

Give $G(F)$ its rational point topology and Borel structure. Choose a regular Haar measure $dg$ and for each $d$ use `ConjugacyMeasures` with a regular two-sided Haar measure on $G_{y_d}(F)$ and compatible measure on the left quotient. All quotient integrands for $1_K$ are integrable. The orbital integral is zero at every $d\ne c$. For any $t\in G(F)$ with $t^{-1}y_ct=x$ and every parameter $r$, the signed sum is
$$
 O_r(1_K)=\frac{dg(K)}{di_c(\{b\in G_{y_c}(F):t^{-1}bt\in K\})}.
$$
In particular it is one when both masses are one. The sign comes from good reduction of the centralizer and quasi-splitness, the weight from the trivial transporter class. The mass ratio keeps the measure dependence of the double coset calculation in Corollary 7.3.
