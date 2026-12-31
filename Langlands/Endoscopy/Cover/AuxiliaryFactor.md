# The four-term factor on an auxiliary extension

`AuxiliaryFactorStatement` is the ordinary splitting calculation for the auxiliary side of Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Proposition 4.5.1, especially p. 67. It uses the quasi-split, nonarchimedean transfer data of `TransferFactor.Weil` and an inverse datum $D'$ for the prime convention. Orbital integrals absorb the discriminant, as in `classicalPrime`.

Fix a $z$-extension $p:H_1\to H$ and a dual central cochain $z$ for $H_1$. Given $b\in H_1(F)$ and $\delta\in G(F)$, use a Langlands–Shelstad choice $c$ at $(p(b),\delta)$. Write $f:T_H\to T$ for its admissible embedding and $x\in T_H(F)$ for its endoscopic point. `IsAuxiliaryValue` represents a value by the following data.

* Take a comparison $a$ of the two $\chi$-data embeddings in `IsDeltaIIITwoCocycle` for $D'$ and the given ordinary sections.
* Take a maximal torus $k:U\to H_1$ representing the preimage of $T_H$ with projection $r:U\to T_H$ over $p$. Use a point $y$ with $k(y)=b$ and $r(y)=x$.
* Evaluate the product
$$
 \Delta_I(c)\,\Delta_{II}(c)\,\Delta_{III_1}(c,\delta)\,
 \langle \widehat{f\circ r}(a)\,\widehat k(z),y\rangle_U.
$$
Here `auxiliaryCocycle` uses the algebraic fundamental group to restrict the central correction. The comparison uses the convention in `ZPairCharacterStatement`, where the inverse correction measures the image of the ordinary section against the reference section.

`classicalZPrime` chooses a represented value for a strongly regular $\delta$ and an admissible choice, extending by zero if none exists. Given a character $\nu$ with `CentralPairing.ViaTorus` for $z$, the statement identifies this function everywhere with
$$
 \operatorname{classicalPrime}(p(b),\delta)\,\nu(b).
$$
For each admissible choice at a strongly regular $\delta$, a number is represented exactly when it equals `classicalZPrime`. This includes existence and independence of the comparison, auxiliary torus, lift and admissible choice. The cochain and its torus presentation are inputs here. The construction of the correction from a specific auxiliary embedding is separate.
