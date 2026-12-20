# Global Tate–Nakayama duality for the adelic quotient of a torus

`GlobalTorusTateNakayamaStatement` is a formulation of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §2, (2.1.1), pp. 373–374, with an explicit normalization of the isomorphism. This is a named global duality input. The module states it for any torus $T$ over a number field $F$.

Write $\Gamma=\mathrm{Gal}(\bar F/F)$ and $B_T=T(\bar F\otimes_F\mathbb A_F)/T(\bar F)$. The diagonal in `TorusAdeleQuotient` comes from the left tensor factor. The action on that factor descends to the quotient. `TorusAdeleH1` uses locally constant cocycles of the absolute Galois group with these discrete coefficients. On the dual side `geometricAction` acts on the geometric cocharacters, and `Components` takes the component group of the fixed points of their complex dual. The statement asserts finiteness and a unique isomorphism with the specified evaluation rule

$$
H^1(\Gamma,B_T)\simeq \operatorname{Hom}(\pi_0(\widehat T^\Gamma),\mathbb C^\times).
$$

## Evaluation rule

`HasAdelicTorusValue` uses a finite Galois splitting field $E$ inside $\bar F$, with group $D$, and a cocharacter $x\in X_*(T_E)$ satisfying $\sum_{s\in D}sx=0$. Let $b(g,t)$ be idèle lifts of a cocycle in idèle classes representing `arithmeticClasses F E`. This is the global fundamental class constructed with the arithmetic local invariants, of invariant $+1/[E:F]$ modulo $\mathbb Z$. Form the cochain

$$
 g\longmapsto \prod_{t\in D} (gt\cdot x)\big(b(g,t)\big)\pmod {T(\bar F)}.
$$

`adelicEvaluation` converts the idèle to a unit of $E\otimes_F\mathbb A_F$, evaluates the cocharacter there and extends the first factor to $\bar F$. The evaluation at a fixed dual point $\kappa$ of the character assigned to $y$ is $v$ exactly when there are such data with the inflated cochain a locally constant cocycle representing $y$ and $v=\kappa(x_{\bar F})$.

The cochain formula is the degree $-1$ Tate construction in `Langlands.Cohomology.Tate.NormZeroCocycle`, written multiplicatively after evaluation. It specifies the convention for (2.1.1) using Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), Lemma 2.2, pp. 616–617, and (3.4.2.2), p. 621. The exponential boundary of the fixed character goes in the first slot of the evaluation cup product. Pairing with the norm-zero class then gives evaluation on the cocharacter in the positive fundamental class convention. The explicit rule, including its independence of the choices, is part of the statement. It does not assert a separate comparison of the two cup product orders discussed in Kottwitz (1986), Lemma 1.6.
