# Proof of unitary transport

`inductionTransport` proves `InductionTransportStatement`, the section
transport and point operator in the construction of Waldspurger,
*La formule des traces locale tordue*, §2.8(1), p. 41 and §2.9, p. 42.
This supplies the transport step for the representation in
Mœglin–Waldspurger, IV.1.2, p. 429.

`TransportData.sectionEquiv` has forward and backward formulas
$$
D(\theta x)=\omega(x^{-1}) A F(x),\qquad
F(x)=\omega(x) A^{-1} D(\theta x).
$$
For $t=\theta s$ the inducing intertwining relation at $s^{-1}$ gives
$r_Q(t^{-1})A=\omega(s^{-1})A r_P(s^{-1})$. This moves the covariance
factor to the correct side in both formulas. Continuity follows by
composition. The character factors cancel in the two composites.

The forward formula preserves pointwise norms in the changed variables.
`Induction.norm_comparison` therefore gives a common positive ratio $c$
of target to source Hilbert norms. Compose the section equivalence with
multiplication by $c^{-1}$ and apply `LinearEquiv.extendOfIsometry` to
the two dense embeddings. For uniqueness, two such transports agree on
each embedded section. Indeed, if the image of the unscaled section is
nonzero then equality of the norms determines its positive multiplier.
If the image is zero both transports vanish there. Continuity and density
then give equality everywhere.

Left translation of the forward formula by $\theta g$ contributes a
factor $\omega(g)$, since $(g^{-1}x)^{-1}=x^{-1}g$. The embedding
respects translation and the positive normalization commutes with the
character. Density thus gives the twisted intertwining relation on the
Hilbert spaces. Composing with $J$ gives the desired point operator.
Its inverse exists as a continuous linear map because both factors are
linear isometry equivalences.
