# Meromorphic and regular values of the classical Weyl product

`PadicMeromorphicProductStatement` combines the algebra of §A.6 with analytic continuation for the p-adic case of Proposition 1.7.2 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3. It is a conditional reduction to same-Levi data. The normalizers use the frame version of the local factors in Arthur, *The endoscopic classification of representations*, §2.3.

## The three arrows

Let $r,s,t$ be lifts between $D,D',D''$ for $a,b,ba$ with `Correction` in a classical frame $U$. The source and intermediate Levi data $L,M$ are standard and satisfy `ClassicalFold.Form`. Assume $a$ is relative from $L$ to $M$ and take realized weight and root paths for the two steps. Fix the parameter `J` on the source weight path. The central character comparison for $\pi$ is required only at $x(-1)$ for the defect cocharacter $x$ of that path.

Write $\sigma_z=\pi_z$ for the unramified twist given by the valuation homomorphism and real base, and $\tau_z=r\sigma_z$ for its Weyl translate. The coordinates $z$ range over $\mathbb C^\iota$ for a finite index type. The first and direct arrows use the pairs $A_\beta$ of `J` and block characters $w_i$. The middle arrow uses $A_{a^{-1}\beta}$ and $aw_i$. In each case the multiplier $\kappa$ is `arrowAt`, with epsilon argument $1/2+\sum_i z_i\beta(w_i)$ in the corresponding coordinates. The same pairs and characters determine `frameWeightData` in the same-Levi normalizer $\rho$. The local constants for both formulas come from `C`.

For a lift $u$ write $T_u$ for `Lift.normalizedOperator`, formed by composing the appropriate same-Levi entry with left translation and multiplying by $\kappa_u$. The product law is

$$
T_t(\sigma_z)=I_{D''}(\mathrm{cast})\circ T_s(\tau_z)\circ T_r(\sigma_z).
$$

Here `LiftProduct.cast` identifies $s(r\sigma_z)$ with $t\sigma_z$ on the inducing space.

## Inputs and conclusions

Let $S,T$ be the two sets of parabolics with prescribed Levi, defined using `std`. Assume $D,r^*D',t^*D''$ belong to $S$. The subgroup $K$ contains all three representatives. For every $Q\in S$ assume $G=QK$ and flat extensions for $\sigma$. Each of the three entries has finitely many separating root Levis. Take meromorphic same-Levi families $I,I'$ on $S,T$ in the sense of `SameLeviFamily.MeromorphicOn`.

At every purely imaginary $z$ assume that both families admit normalized values in the sense of `IsNormalizedValue`. Assume the chosen values multiply on the indicated triple in $S$ and that left translation by $r$ intertwines the entry from $r^*D'$ to $t^*D''$ with the entry from $D'$ to $s^*D''$.

* At each such $z$ the product law holds for the chosen normalized values. All three arrows satisfy `Lift.HasNormalizedGerm`. For each flat section, evaluation point and linear form on the inducing space, the resulting scalar has an analytic germ agreeing with the quotient on an open set whose closure contains a neighborhood of $z$. The germ also agrees locally with the chosen values wherever they exist.
* On one dense open subset of the full complex parameter space the product law holds for the quotient entries $\rho^{-1}I$ and $(\rho')^{-1}I'$.

Application to a tempered representation requires the parameter, shifts and same-Levi integral families with the intended measures, as well as the stated existence and identity hypotheses. The statement does not construct those families or identify arbitrary block characters with the parameter of the twist.
