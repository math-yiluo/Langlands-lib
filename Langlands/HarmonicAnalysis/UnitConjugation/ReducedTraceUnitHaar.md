# Haar measure from the reduced-trace pairing

In a splitting chart of a central simple algebra, the reduced trace of a
product is the trace of the corresponding matrix product. This makes the
pairing symmetric. If an element pairs to zero with every element of the
algebra, its scalar extension pairs to zero with every matrix by linearity
and tensor spanning. Pairing with matrix units detects every entry, so the
original element is zero.

The measure assertions require more structure. Let `F` be a nonarchimedean
local field and `A` a finite-dimensional central simple `F`-algebra with its
module topology. Equip `A` and its unit group with their Borel measurable
structures, and let `ψ` be a continuous nontrivial unitary additive character
of `F` (a `UnitaryAdditiveCharacter`). The paragraph above applies over any
field.

The symmetric nondegenerate reduced-trace pairing and `ψ` give a self-dual
bicharacter. Its self-dual measure
`reducedTraceSelfDualMeasure` is additive Haar on the algebra
(`reducedTraceSelfDualMeasure_isAddHaarMeasure`). For this measure, applying the
Fourier transform twice sends a Schwartz–Bruhat function `φ` to `x ↦ φ (-x)`
(`bicharacterFourier_bicharacterFourier_selfDualMeasure`). Also `reducedTraceUnitHaar_eq`
expresses `reducedTraceUnitHaar` through it. The inverse left-multiplication modulus in
`reducedTraceUnitHaar` is the weight of `unitHaarDensity`, so the normalized
measure on the unit group is Haar. Since unit conjugation preserves the
reduced-trace pairing, `pairingUnitHaarUnimodularity` gives right invariance.
