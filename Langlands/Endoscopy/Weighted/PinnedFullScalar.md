# Evaluating the scalar of a row in a proper Levi

`ExponentialPosition.FullTransfer.Normalization` specifies a level inclusion on the original Levi, a reduction of the full pinning to a Levi pinning, and a realization of the latter with the same bundle as an unramified reference. This is an internal combination of `LeviPinningReduction` with the exponential calculation of `ExponentialCoverCorrection`. It extends the scalar calculation of `PinnedExponentialScalar` to a matching in the preimage of a Levi in the full derived cover.

`trivial_cover` applies the source parameter on the original Levi to rational points of **its own** derived cover. The ambient group bound restricts to the Levi by the closed inclusion. Thus `initial_trivial` can apply `CoverDifferential.character_exponential` to the initial exponential of the shifted row, using the level inclusion for the integral correction. `source_lift` then removes the integral torsion translate. This calculation does not require the initial exponential to be integral.

`Normalization.relative` compares the relative constant to the one on the reduced pinning and uses the common bundle to evaluate it at one. In `Normalization.scalar`, the multiplier of `PinnedFullTransfer` is therefore

\[
  \operatorname{lift}_{\rm target}(q)^{-1}\operatorname{lift}_{\rm source}(\mathrm{base}).
\]

`Normalization.one_iff` tests equality of the two indicated lift values. The calculation keeps the original Lie origin. Changing that origin can contribute a further factor.
