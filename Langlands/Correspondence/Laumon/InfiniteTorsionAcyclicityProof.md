# Universal local acyclicity of the torsion Fourier kernel

`Langlands.Henniart.Laumon.infiniteFourierTorsionAcyclicity` proves
`Langlands.Henniart.Laumon.InfiniteFourierTorsionAcyclicityStatement`. For every finite
field `k`, finite commutative coefficient ring `T` in which `#k` is a unit, and additive
character `ψ` with `ψ(a) − 1` a unit for some `a : k`, the projection `A × D' → D'`
is locally acyclic relative to the zero-extended torsion Artin–Schreier kernel after
every base change to `D'`. Here `A` is the affine source line and `D'` is the projective
completion of the dual affine line.

The proof applies `infiniteFourierTorsionAcyclicity_of_transport`. On the dual affine
chart the kernel is locally constant and the projection is smooth. On the chart at
infinity, with coordinate `z = 1/x'`, the kernel is the extension by zero of the
character sheaf of `x/z`. For invertible `x`, the covering of `x/z` extends to a finite
cover and the character sheaf extends as a direct summand of the pushforward of the
constant sheaf. The projection from the cover factors through a universal homeomorphism
and a smooth morphism. For `x = z = 0`, translation by `1` in the source coordinate
compares the two local acyclicity tests using the zero stalk at `z = 0` and the
triviality of the additional character factor on the geometric fibres in the test.
`InfiniteTorsionAcyclicityReduction` gives the chart calculations and assembles them over
an arbitrary base change.

The proof supplies the six transport properties by their theorems
`locallyAcyclicRetract`, `locallyAcyclicSourceOpenImmersion`,
`locallyAcyclicTargetOpenImmersion`, `locallyAcyclicFiniteDirectImage`,
`locallyAcyclicUniversalHomeomorphism` and `locallyAcyclicVanishingCyclesComparison`.

The source is N. Katz and G. Laumon, *Transformation de Fourier et majoration de sommes
exponentielles*, Publ. Math. IHÉS 62 (1985), Théorème (2.4.4), printed pp. 159–160,
using the proof of Théorème (2.4.1) and Lemme (2.4.2), printed pp. 156–159. The formalized
comparison is ordinary relative local acyclicity after arbitrary base change, with
the explicit unit hypotheses above.
