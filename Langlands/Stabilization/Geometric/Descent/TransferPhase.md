# The centralizer phase and the inverse Tate value

Arthur, *A stable trace formula II. Global descent formulas*, §5, (5.5) on p. 64 and (5.10) on pp. 67–71, relates a corrected torus cocycle to a Hasse pairing. This module proves the relation for classes presented on a covering torus. `arithmetic` uses `TransferTorusAdjunctionStatement` to choose a single family of reductive pairings over the number field, via `TorusFamily.hasse`. The evaluation works for any `HasseFamily` with those compatibility properties.

For a Hasse class $x$ of $I$ and a locally trivial dual central cocycle $a$, a `PhasePresentation` gives a $z$-extension $H\to I$, an exact sequence of tori $R\to T\to D$ with $D$ the cocenter of $H$, and a map $T\to H$ over $D$. It requires two representations on these tori.

* A `TorusLift` has geometric cocycle $\mu$ on $T$ whose class maps to the Galois class of the chosen Hasse lift of $x$ to $H$. It includes a trivialization over the adeles after projection to $D$.
* A dual point $s$ of $T$ restricts to the fixed point $\kappa$ of the dual of $R$. Its discrepancy $s-\sigma s$ is the restriction of $a(\sigma)$ along $T\to H\to I$.

`projected` uses naturality of the Galois class and composition on geometric points to identify the projection of $\mu$ with the class of `HasseCover.project`. The dual condition yields `HasseCover.dual_boundary`. With $\nu$ the corrected class of `TorusLift`, `value` is the unit $\operatorname{tate}_R(\nu)([\kappa])$. `inverse_pairing` applies `TorusSequence.inverse_pairing` on $D$ and `HasseCover.pairing` to obtain

$$
 \operatorname{tate}_R(\nu)([\kappa]) = \langle x,[a]\rangle_I^{-1}.
$$

For a represented centralizer $I\to G$, `phase_eq` specializes to the Hasse class of an actual rational class in one adelic conjugacy class. Given a simply connected derived group of $G$ and its torus quotient as in `HasseFamily.data`, the character `HasseData.phase` used to average over rational classes is the inverse of `value`. This does not assert existence of the torus presentations or identify a transfer factor with this character.
