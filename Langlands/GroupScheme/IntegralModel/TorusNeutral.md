# Neutral models of tori over local fields

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.8 and the proof of Proposition 3.9.2, uses the maximal bounded subgroup of the generic torus over the geometric disc and the relative identity component of the associated model. The neutral subgroup occurs in Corollary 8.2.10. This module gives a related construction over a nonarchimedean local field $F$, using the maximal unramified extension $K$ inside a separable closure of $F$.

For a commutative group scheme $T$ over $F$, `IntegralModel.BoundedTorusModel T` requires $T$ to be a torus. It gives a smooth affine integral model and its relative identity component, with both generic fibres identified with $T$. The defining condition on the full model is that its integral points over $\mathcal O_K$ are the common kernel of the valuations of all $K$-rational characters of $T_K$. There is no requirement of connectedness on the special fibre of the full model.

* `BoundedTorusModel.nonempty` applies the smooth bounded model theorem for tori over $K$. Replacing the valuation by the equivalent integer-normalized one leaves the kernel unchanged. Coefficient conjugation preserves that kernel because it preserves the valuation and permutes rational characters. Unramified smooth descent therefore gives a full model over $\mathcal O_F$. Taking the relative identity component gives the neutral model since the generic torus is geometrically connected. `connected` verifies connectedness of its special fibre.
* `fullMap` extends any homomorphism of generic tori. Pulling back characters shows that the map preserves the unramified integral points, so the smooth homomorphism extension theorem applies. `neutralMap` restricts it to the relative identity components by geometric connectedness of the source component.
* `neutralPoints_eq` applies the construction to the identity in both directions. Thus the image of the integral points of the neutral model in $T(F)$ is independent of the choice of bounded model.

These results concern integral models over $F$ and their unramified points. Identifying a Picard component quotient after completion requires a separate comparison.
