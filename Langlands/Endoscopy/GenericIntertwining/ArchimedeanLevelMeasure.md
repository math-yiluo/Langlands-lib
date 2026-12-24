# Transport of the Weyl quotient measure under induction in stages

This is an internal measure calculation for the induction in stages used in AGIKMS v3, §§1.7 and 2.1–2.3, in the comparison of Theorem 1.8.1. Fix an outer parabolic pair $P$ and two pairs $Q,S$ in its zero Levi. For a Weyl lift $w$ from $Q$ to $S$, `ArchimedeanRefinement` gives a bijection `w.quotientEquiv` from the inner integration domain to that for the ambient lift. The measure normalization here is **pushforward** along that particular bijection.

## The two quotient topologies

`quotientHomeomorph` upgrades the bijection to a homeomorphism. Inclusion of the inner radical induces the forward map, hence continuity follows from the quotient topology. A representative of an ambient class factors as $yt$, with $y$ in the radical of $S$ and $t$ in the outer radical. Its inner factor equals the image under `P.inducingLevi`. This proves that the inner factor is continuous and multiplicative, even though the definition initially chooses a factorization. The conjugate of $t$ by $y$ and then by the inverse Weyl representative is still in the outer radical. It thus belongs to the radical of the refined source. The class of $y$ therefore gives the inverse map, continuous again by the quotient topology.

## The measure law

For Borel structures on both quotients, `measurePreserving_quotientEquiv` gives the measure compatibility used in `comparison_of_level_integrals` with `ambientMeasure`. The homeomorphism transfers finiteness on compact sets. Right translation by an ambient representative corresponds to right translation by its inner factor, by multiplicativity of the projection. Applying the composition law for pushforwards proves `ambientMeasure_right`. For an inner measure finite on compact sets and satisfying `MeasureLaw`, `measureLaw_ambientMeasure` then uses `measureLaw_of_right` from `ArchimedeanQuotientJacobian` to obtain the ambient Levi Jacobian as well. This fixes the scale by the inner measure and makes no assertion that an independently chosen ambient measure has that scale.
