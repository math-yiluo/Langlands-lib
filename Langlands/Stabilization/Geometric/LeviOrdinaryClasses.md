# Ordinary finite factors and height support

The ordinary factors in the products of Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–40, (3.10)–(3.12′), require compact support modulo the centre. This module gives a criterion on the orbital class for the local multiple group tests of `LeviLocalClasses`, with their unitary central character and intrinsic height charts.

`compactSpace` requires each component test to have compact support modulo the embedded torus. Its image in functions on the local multiple group is `ordinary`. For a class \(x\), `FiniteHeights` requires a finite set \(S_j\) of heights on each component \(j\) such that the regular value at an index \(k\) can be nonzero only when
\[
  H(k)+H(z)\in S_j
\]
for some element \(z\) of the central image. These are full local Levi heights. This is stronger in general than bounding only the projection to the ambient group.

`finiteHeights_iff` characterizes classes admitting an ordinary representative by this condition. For necessity, the image of a compact set of support representatives under a locally constant height is finite. Its central saturation contains every height of a nonzero value of the function. The corresponding indicator cut fixes the function, hence its orbital values vanish outside the same saturation by `central_orbital_saturatedCut`. For sufficiency, cut each component of an arbitrary representative by the indicator of the central saturation of \(S_j\). The finite union of the compact height slices supplies compact support modulo the centre by `saturatedCut_mem`. All orbital values are preserved, so the tagged orbital quotient identifies the resulting representative with \(x\).

`hecke` verifies the local transformation and smoothness conditions on each almost compact test by transporting the character back to the torus and using the common level of the component. Since the place is finite, the archimedean type condition is vacuous. `ordinaryFactor` combines this with the support of the ordinary representative to supply the ordinary factor requirement on every global component.
