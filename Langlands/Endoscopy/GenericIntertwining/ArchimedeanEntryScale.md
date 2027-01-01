# The correction at a single inverted pair

`DeterminesVolumeScale` asks that for every weight observed on a
specified phase the vector volume test hold exactly at the proposed
correction. The detection and image hypotheses of `volumeScale_of_images`
provide a weight to which this criterion applies, up to duality.

Fix a real additive character parameter $a\ne0$, a complete GL flag, a
spectrum detected over $a$ and a signed frame in `MatrixFrame.read 1`.
If each real coordinate has measure scale $r\ne0$, the value of
`RootSpectrum.volumeScale` at any ordered pair of distinct entries is

$$\frac{\sqrt{|a|}}{r}\quad\text{over }\mathbb R,\qquad
  \frac{2|a|}{r^2}\quad\text{over }\mathbb C.$$

`glReal_entryScale_one` and `glComplex_entryScale_one` therefore give
one for the scales `groundScale a` and
`complexLebesgueScale (realToComplex a)` respectively. The latter is a
scale on **each real coordinate** of a complex entry.

`Detected.volumeScale_of_images` compares both root images with the
detected phase. Reversing the circle replaces the observed block by its
dual, which gives the same vector test. If every weight in the specified
coordinates has the same unique solution, the choice defining
`volumeScale` equals it. The two-coordinate GL embeddings supply the
images. The real and complex cases of `Weight` then reduce to
`FlagPair.real_entry_volume` and `FlagPair.complex_entry_volume`.
`complexLebesgueScale_pow` supplies the factor two in the complex
self-dual measure. The proof uses no nontriviality assumption on the
inducing space, since it only needs to determine the measure.

This calculation derives the change of measure needed in
`LinearDirections.pairFactor` from the rank-one vector tests and the
self-dual character conventions for AGIKMS v3 §1.7 pp. 24–25 and
Theorem 1.8.1 p. 27. It addresses the measure contribution alone.
