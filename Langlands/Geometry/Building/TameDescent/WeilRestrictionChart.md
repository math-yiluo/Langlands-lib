# Rescaled affine roots and building charts

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Definition 6.3.4 and §§7.4 and 7.6, define ordinary affine roots, sharp fixers and the reduced building quotient of the valuation apartment. For the normalized comparison in Proposition 9.11.1(1), the quotient construction needs the point and normalizer comparisons, while the facet comparison also uses the scale of the affine-root values.

The filtration comparison at depth zero identifies the root fixers of a singleton. The bijection on relative roots then identifies their subgroup suprema, which are the sharp fixers used by `congrBuildingEquiv`. The resulting quotient equivalence sends the class of \((g,x)\) to the class of the corresponding group point and apartment point.

The affine functional on the upstairs apartment is obtained by inverse precomposition with the chart equivalence and multiplication by the positive scale \(d\). Its derivative is the corresponding root form exactly when the original derivative is a root form. The weak and strict depth comparisons match the two affine root groups in Definition 6.3.4. The double root groups match by the linear character comparison. Together these identify precisely the ordinary affine roots. Positive rescaling preserves signs, so the equivalence carries full facets in both directions.
