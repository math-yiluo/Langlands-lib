# Selection from a common pair tower

`MixedTowerSelectionStatement` gives a conditional Jacquet calculation for [AGIKMS, §7.6, step (c), p. 132 and Theorem C.4.4(2), pp. 175–176](https://arxiv.org/abs/2410.13504v3). The packet table can have distinct field and group universes and larger representation spaces. The result concerns the selection segment. The subsequent scalar comparison also requires the sign and parity conditions of case (4c).

Fix a chain $C$ on $\phi$, a Jacquet table $M$ with Levi data $D$, packet operators $O$, a family origin $\sigma$, and a degree bound $N$. Write $d=C.d$, $m=C.m$, $r=\operatorname{rank}(\rho)$. Write $A,I,Z,R$ for the full, positive, negative and interior induction operators. Fix the negative linear factor $Y$ of rank $r(d-1)$. The hypotheses include `MixedTowerSelection.Lemmas` and `StarPairMultiplicityStatement` for the indicated universes.

For each family member $b$ with $\deg b+2rd\le N$, take an `Insertion`. This presents a bounded key over the key of $b$, preserves the old labels and adds two copies of $(\rho,d)$. Assume compatibility, the two tempered fibers, a listed full Levi whose linear model agrees with the presentation, and actual induction columns for $A$. Only when $\phi=\phi_b+m[(\rho,d)]$ require the two listed stages of ranks $r$ and $r(d-1)$ with compact inner quotient and the linear endpoint projection to the endpoint and $Y$.

These insertions give `StarPairShortening.Raise` throughout this range. This first conclusion is available before choosing a `MixedPairTower.Result`. For any such tower assume the following additional data.

* The linear labels are attached twists, $r>0$, and the tower and support geometry hold. The four operators have `PairSeries`, with finite induction at indices $d<e\le C.t$ of the chain parity.
* When $d>2$, the interior and negative ranks admit upward Levis. There are interior inducing columns for $R$, charts grouping the two ranks in either order and an equivalence of the two linear products.
* At one member $\tau$ of the scope with parameter `C.afterEven`, take `MixedTailTarget.Positive` for $I$. Use the Levi duality geometry, admissibility of $Y$, its linear exchange with the positive factor and twisted dual equivalences for the two groups' irreducibles.

Then $I$ agrees with the standard characters of that family and commutes with the Jacquet operator at every $e>d$. For each in-scope $\xi$ of parameter $\phi$ and degree at most $N$, there is a `PairOccurrence.MixedSelectionTable.Segment` at $\xi$ with exactly the tower's bounded segment. Its predecessor condition uses actual occurrence in the full pair column. The origin $\sigma$ need not be $\xi$.
