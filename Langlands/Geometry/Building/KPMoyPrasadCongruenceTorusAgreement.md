# Agreement of the two torus comparisons in the integer-shift range

This module compares, on depth-`r` points of a weakly induced torus `T` over
`K`, the representative form `moyPrasadWeaklyInducedTorusHom` of the comparison
of Kaletha–Prasad Proposition B.6.9 with the integer-shift homomorphism
`minimalCongruentMoyPrasadHom` of Proposition B.10.16, for
`1 ≤ r ≤ s ≤ r + ⌊r⌋` and `s ≤ 2r`.

- `moyPrasadWeaklyInducedTorusHom_eq_integerShift` states that the two
  homomorphisms on `T(K)_r` are equal. The proof applies
  `minimalCongruentMoyPrasad_eq_ofWeaklyInduced` (module
  `TorusFiltration.TorusMoyPrasadAgreement`) with the congruence-model Lie
  lattice statement `congruenceModelLieLattice` and congruence–Lie
  functoriality `congruenceLieFunctoriality`. That theorem identifies the two
  maps on the quotients `T(K)_r / T(K)_s`. Evaluating at the class of a point
  and using `minimalCongruentMoyPrasad_mk` gives the equality on points.
- `moyPrasadWeaklyInducedTorusHom_eq_mk` takes that equality as its hypothesis
  and computes the value of the weakly induced comparison on a point `g`.
  Write `M` for the minimal congruent model at the fractional base
  `r − ⌊r⌋` and `n` for the level `⌊r⌋`. Let `Z` be a representative of the
  congruence–Lie value of `g` in the level-`n` Lie lattice of `M`. If `Z`
  lies in the depth-`r` Lie lattice, the comparison sends `g` to the class
  of `Z`. The proof unfolds the integer-shift homomorphism with
  `minimalCongruentMoyPrasadHom_apply` and substitutes the given value.
