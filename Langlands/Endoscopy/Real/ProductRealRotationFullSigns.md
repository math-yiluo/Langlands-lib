# Chamber coordinates on the full centralizer

Fix a chamber $C$ for a product of degree $2(m+1)$ on the orthogonal side and an orthogonal section $\varphi$ of the real Weil group. `SignBlock.FullSigns` combines a `Presentation` of the unsigned ordered exponent with a full parametrization

$$
 Y\colon \operatorname{PairSigns}(m)\times\{\pm1\}
      \overset{\sim}{\longrightarrow} Z_{\mathrm O}(\varphi).
$$

The two parametrizations use the same lift and conjugator. In the transported coordinates $Y(r,a)$ acts by the plane signs and the outer component $a$, via `IsEllipticLift.signExtension` and `EvenOrthogonal.assemble`. The second coordinate is `parameterComponent`. The projection `FullSigns.proj` is the first coordinate of the inverse. `proj_apply` and `proj_prod` record the projection formula and the bijectivity of the coordinate pair. `equiv_one` recovers the special parametrization at $a=1$ by cancelling the conjugator and evaluating the component at the identity.

## Existence and independence

`FullSigns.nonempty` assumes discrete matching data, outer stability of $\varphi$ and orthogonal blocks indexed by a finite ordinal. Stability gives both orientations by `OrientedSpectrum.iff_signed`. Apply `Presentation.nonempty` to the unsigned exponent and the equivariant lift from `realTorusLift`. By `Chamber.stable_iff_last_zero` its smallest weight is zero. Thus `Chamber.ordered_eq_stableExponent` identifies the exponent with the stable list in chamber coordinates. `TorusCocycle.composed_ofWeights` converts its cocycle into the shifted section. The blocks have both real lines by `RealOddBlocksStatement.stable`, so `realTorusCentralizer` supplies the full signs with exactly this conjugator.

`FullSigns.equiv_unique` proves equality of the full parametrizations for any two such data at fixed chamber and section. The lifts agree by `IsEllipticLift.unique`. The quotient of the two conjugators centralizes the original section by their transport equations. It therefore belongs to the full centralizer, where it commutes with every element since $Y$ identifies that group with a product of signs. Cancelling this quotient in the full transport equations gives the assertion.
