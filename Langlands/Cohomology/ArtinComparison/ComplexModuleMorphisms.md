# Module pullbacks and direct images on complex points

For a morphism `f : X ⟶ Y` of schemes over `Spec ℂ`, `complexHolomorphicRingMap f`
pulls holomorphic functions back along `complexPointMap f`. Holomorphy follows from
`IsComplexAnalyticAt.pullback`, and the construction respects restriction to open sets.
`complexModulePullback` and `complexModulePushforward` are the adjoint inverse and direct
image functors for this ring map. `complexModuleAnalytificationAdjunction` supplies the
adjunction for `complexModuleAnalytification`, the inverse image along the map from complex
points to scheme points.

The square of continuous maps commutes by evaluation at the closed point of `Spec ℂ`.
The two composites of ring maps agree because regular functions evaluate on complex
points compatibly with scheme pullback (`complexLocalValue_map`). Lean composes the two
pairs of direct images and identifies the composites via this equality. Taking the left
adjoints to the two composite direct images gives
`complexModulePullbackAnalytificationIso`. Taking the mate of the direct-image square
along the two vertical analytification adjunctions gives `complexModuleDirectImageComparison`.
Its component at an algebraic module `F` has source `(f_* F)^an` and target `f^an_*(F^an)`.

The construction is the one in SGA 1, Exposé XII, §4.1, equation (4.1.1) with `p = 0`
(printed pp. 247–248, PDF pp. 263–264). In degree zero the composite in §4.1 comes from the unit
of analytification and the identification of the two direct images, so the mate gives
the indicated map without derived direct images. The inverse images here use the
holomorphic functions on complex points. The source defines analytification on general
complex analytic spaces, including spaces with nilpotents. The module constructs the
comparison for the Library's scalar sheaves. Invertibility of this map under geometric
hypotheses is a separate comparison theorem.

A. Grothendieck et al., *Revêtements étales et groupe fondamental*, SGA 1,
Exposé XII, §§1.3 and 4.1. Literature ID `sga1-arxiv-math-0206203v2`.
