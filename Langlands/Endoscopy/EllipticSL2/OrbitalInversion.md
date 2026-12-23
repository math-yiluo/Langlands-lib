# Recovering the two rational orbital integrals

Let $E=F[\sqrt d]$ be quadratic over a field of characteristic zero with [the two local classes](Local.md). Fix a regular norm-one element $z$ and a nonnorm $u$. The two representatives are $M_d(z)$ and its scaling by $u$. Write $O_0,O_1$ for their rational orbital integrals with the given quotient measures. `Geometric.stableIntegral` is the stable orbital integral on the [geometric family](GeometricMeasure.md) over an algebraically closed Galois extension. By `stableIntegral_eq` its value is $O_0+O_1$.

Take an absolute value $v$, a nonzero complex constant $L$ and a pinning scale $t\in F^\times$. Write

$$C(z)=\kappa(t)\,\mathrm{baseFactor}(v,L,z).$$

This is nonzero by `transferCoefficient_ne_zero`. Indeed the sign has square one and the base factor is the [matching factor](Factors.md) at $M_d(z)$, which is nonzero for regular $z$.

`Geometric.orbitFromTransfer` evaluates the expression

$$\frac{1}{2}\left(S+\mathrm{classSign}(z,\delta)\frac{y}{C(z)}\right).$$

The theorem `orbitFromTransfer_iff` proves that the expression gives $O_i$ at both representatives exactly when $S$ is the stable integral and $y=C(z)(O_0-O_1)$. The proof substitutes the signs $1,-1$, clears $C(z)$ and adds or subtracts the two equations. `transfers_iff_orbitFromTransfer` uses this equivalence at each regular $z$ to characterize [ordinary transfer](Transfer.md). `orbitFromTransfer_of_isConj` allows any rational conjugate of the representative in the sign, using trace invariance and the local class criterion.

This is two-element Fourier inversion applied to the orbital identities of T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, pp. 58–59, (2.5.1) and Example 3.37, pp. 74–75. The algebraic inversion requires only the stated hypotheses on the two classes, the factor and the measures. It makes no extension claim at singular elements.
