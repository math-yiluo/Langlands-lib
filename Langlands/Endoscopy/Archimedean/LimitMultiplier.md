# Character changes and strong specialization

`LimitMultiplierStatement` describes the effect of multiplying a twisted representation by a unitary multiplier $C$, with ordinary character $\chi$ and factor $b$ on the twisted space. Its applications are the imaginary twists of Mœglin–Waldspurger IV.1.2, p. 429, and the first character change of IV.1.6, p. 438. The operators are those of the parabolic construction in Waldspurger, *La formule des traces locale tordue*, §2.8, pp. 40–41.

Take a normalizer lift $p$, pairs $P,Q$ with its Levi, exponents $\nu,\eta$ and shifts $\mu,\xi$ for $\chi$ on the respective split groups. Let $V,W$ be the two isometries specified by `IsModification`, which multiplies sections by $\chi(x^{-1})$. Let $J$ be any unitary map from the induction for $Q$ to that for $P$ and write $J'=VJW^{-1}$. The condition `IsLimitIntertwiner` for $J'$ at the modified data $(\eta+\xi,\nu+\mu)$ is equivalent to that for $J$ at $(\eta,\nu)$. This concerns simultaneous imaginary displacements in every ambient real direction. In compact pictures the section formula for the isometries is independent of the displacement, which motivates the assertion in both directions.

Suppose this condition holds. For each twisted intertwiner $T$ induced by $p$ using $J$, there exists a unique twisted intertwiner $T'$ induced by the modified lift using $J'$ with the following properties. Their extensions satisfy
$$
\widetilde T'(\gamma)Vx=b(\gamma)V\widetilde T(\gamma)x.
$$
For every Borel structure as in the statement, measure, chart and scalar $c$, `HasTrace` for $\widetilde T'$ against $f$ with value $c$ is equivalent to `HasTrace` for $\widetilde T$ against $bf$ with that value. This equivalence of trace predicates includes no assertion of trace class for arbitrary functions.
