# Conjugation and the split direction in orbital vanishing

These are auxiliary facts for applying the Selberg principle in the setting of
`SquareIntegrableCoefficientSelbergStatement`. The classical conclusion is in
Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966), §33,
Theorem 11, printed p. 78. The arguments here concern the Library's choices of
quotient measures and split Lie subspaces.

* `orbitalIntegralOn_eq_zero_of_conj` reduces vanishing at $\gamma$ for an
  arbitrary compatible choice of measures to vanishing for all choices at
  $x\gamma x^{-1}$, with $x$ in the zero group. Use the conjugation formula
  for twisted orbital integrals with the identity twist and conjugator
  $x^{-1}$. Push both the centralizer measure and quotient measure forward
  through the corresponding equivalences. The ambient Haar measure stays fixed.
* `not_isEllipticRegular_conj` uses invariance of regularity and the fact that
  conjugation by $x^{-1}$ maps the centralizer in the zero group of the
  conjugate onto the original one. Compactness would therefore pull back.
* `ParabolicPair.exists_nonzero_splitZeroPart` concerns a parabolic whose
  split part is the noncompact part of a Cartan subalgebra stable under the
  Cartan involution. If the split zero part vanished, subtracting the projection
  to the split center from any vector of the split Lie part would give zero.
  The split Lie part would then equal the split center, forcing ellipticity.
  Hence a non-elliptic Cartan supplies a nonzero split zero direction.
