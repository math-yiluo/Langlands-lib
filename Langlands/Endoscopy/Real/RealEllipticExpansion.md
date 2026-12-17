# Elliptic Weyl sum for arbitrary transporters

The signed plane calculation in `EllipticExpansion` combines [Kaletha–Mezo, §6.9, (6.9.3)–(6.9.5), and §6.10, (6.10.1)–(6.10.3)](https://arxiv.org/abs/2605.06922v1) with the determinant and compound pairing models in `EllipticDenominator` and `EllipticCross`. The result compares finite expressions. Identifying them with packet characters and geometric endoscopic transfer requires further input.

## The three sums

Fix signed charts $E,F$ of signs $s,t$ with special transition. The target chart realizes a real twisted element $\delta$ with compact coordinates $u$ of simple twisted spectrum. Let $k$ be strictly decreasing and positive. For each signed order $w$ choose any special complex isometry carrying $X_E(k)$ to the $w$-translate of $X_F(k)$ in the sense of `EllipticTransport.Moves`. Write $p_w=(z_w,a_w)$ for a cycle representing this isometry and $u$ in the sense of `ComplexChart.Represents`.

Take a normalized pairing $P$, signs $r$ and a natural character weight $b$ zero on the last plane. With $\nu$ the class of the inverse frequency $(r,b)^{-1}$ under `normalClass`, `weylSum` is

$$(-1)^{m(m+1)/2}\sum_w
 \frac{P(\nu,[p_w])^{-1}}
 {\det(1-\operatorname{Ad}(a_w\rtimes\theta)\mid\mathfrak u^-)}.$$

Here $\mathfrak u^-$ is `EllipticDenominator.lower` and `chamber` uses the actual determinant of the restricted operator. `summand_eq` uses the reciprocal of the inverse-parameter evaluation. This gives the sign label times the **positive** character. The change of lift divides the cycle by a boundary, preserving the denominator product. The denominator assertion and simplicity of the spectrum give nonvanishing. `real_eq` expands the sum over real conjugates by `EllipticSliced.expand_real` and applies this computation term by term.

`Agreement` records the equality of `EllipticSliced.realSum`, `weylSum` and `EllipticSliced.relatedSum` with `EllipticCross.factor`. The cycles used in the Weyl sum are the first projections of exactly the compatible pairs used in the transfer factors. The statement also records the unique representative of each conjugacy class of translated tuples and constancy of the factor on each such class.

## Hypotheses and lifts

`Hypotheses` collects the toral, Weyl, sliced conjugacy, Weyl sum, connected determinant, discriminant, denominator and cross product assertions. Under these inputs `agreement` applies to any lift homomorphism $\pi$ to the ordinary circles, given a compatible compound pairing, compatible pairs and a connected character taking the shifted values on those lifts. The proof applies `all_moves` to recover the signed Weyl lifts times rotations, then combines `real_eq` and `EllipticSliced.comparison`.

For $\pi$ the identity, `lifted` uses the ordinary coordinates of $w^*u$ since the boundary only affects the last entry of the torus point. `first_injective` proves that the twisted cycle determines its lift, and `lift_exists` constructs it from any special transporter. Assuming also the pairing and compound pairing assertions, `expansion` proves `Expansion`. It chooses the pairings and real conjugates once, proves that a family of special transporters exists and, for **every** such family, gives the unique family of compatible pairs satisfying the representation and comparison conditions. The connected character in this case is `connectedCharacter r b`. The transfer factor in `Agreement` uses the unit splitting and epsilon conventions of `EllipticCross.factor`.
