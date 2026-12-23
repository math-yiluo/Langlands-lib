# Standard pairs in the middle Levi and their Weyl operators

This module derives the translated integral formula needed for the length-additive reduction in AGIKMS v3, §§2.1–2.3, using the scalar measure convention of §§1.2 and 1.7.

Let $a,b,w$ be lifts between the three dynamic data of $\chi,\psi,\xi$, with $w=baz$ and $z$ central in the source Levi. Take $\alpha=a\chi a^{-1}$ and $\psi_2=b^{-1}\xi b$ with the same centralizer as $\psi$. Fix a compact model, a scalar additive Haar measure $\mu_0$, and an identification of the inducing representation transported by $a$ with a smooth representation of the middle Levi.

`CompactModel.returnStandard` takes a standard operator from $P(\alpha)$ to $P(\psi_2)$ at this Levi to an intertwiner from the original source to the target induced using $w$. It uses the two parabolic conjugations and the central correction of the product. The scalar scale is the real value of
$$
\mu_0(\mathcal O)^{\operatorname{inversionDimension}(w)}.
$$
In `integrates_returnStandard` the representative $b$ belongs to the compact subgroup and the moved source for $w$ and final cocharacter lie on the chosen torus. For an operator satisfying the smooth standard integral with `pairQuotientMeasure`, apply `LiftProduct.exists_realizes_returnStandard`. Compatibility of the pair quotient gives right invariance and `pairQuotient_mass` gives unit initial mass. Compactness of $\mathcal O$ makes the rescaled mass finite. The resulting quotient integral is the scalar coordinate formula by `IntegralLift.integrates_iff_realizes`.

When $\alpha$ and $\psi_2$ are also on the torus, the central split torus character theorem supplies squared-modulus compatibility. For a full-domain unramified parameter and an identification with the corresponding twist, `CompactModel.returnPair` uses `pairFamily` itself. The preceding calculation applied to `pairFamily_spec` proves `integrates_returnPair` for this operator.
