# Agreement on the depth group in the integer-shift range

This module shows that a product comparison equals the integer-shift
comparison `D.hom` of a congruence datum `D`. It applies in the depth range of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §13.5,
alternative (2), and assumes that the weakly induced torus comparison equals
the integer-shift torus homomorphism.

- `congruenceLieHom_eq_mk_of_level_eq` transports an equation for a
  congruence–Lie value with a given representative. It passes to equal
  levels `n = n'` and `m = m'` and to the same point and representative at
  the new level. The proof substitutes the equalities.
- `IsMoyPrasadProductHom.eq_congruence_on_torus` treats a point `g` in the
  image of the depth-`r` torus filtration. The level `n` of `D` is `⌊r⌋`, and
  its starting depth `r₀` is the fractional base `r − ⌊r⌋`. The minimal
  congruent torus model at depth `r₀` maps to the source model of `D` by the
  extension criterion for smooth models. Take a representative `Z` of the
  congruence–Lie value of the torus point at level `n`.
  `moyPrasadWeaklyInducedTorusHom_eq_mk` shows that the torus comparison sends
  the point to the class of `Z`. The product comparison therefore sends `g`
  to the class of the differential of `Z`. The level-transport lemma moves the
  value from the second level `2n` to `n + n`.
  `MoyPrasadCongruenceData.hom_eq_mk_of_modelHom` then gives the same class
  for `D.hom g`.
- `IsMoyPrasadProductHom.eq_congruence` combines the torus case with
  `IsMoyPrasadProductHom.eq_congruence_on_rootBlock`. It concludes by
  `minimalCongruentMoyPrasad_hom_ext`: a homomorphism on the depth group is
  determined by its values on the torus image and the indivisible root blocks.
