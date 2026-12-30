# Generic sections and lifts for tori on curves

The purpose of `CurveRationalLifts` is to construct frames and lift changes of frame on nonempty opens of integral curves. These are consequences of Tsen's theorem and the norm criterion for triviality of torus cocycles. The arguments also apply to the integral étale neighbourhoods used to modify bundles.

## Fields

`FppfTorsor.exists_section_of_quasiAlgClosed` treats a torsor under a torus over a C₁ field $F$. The torus is smooth and affine. The torsor is affine by descent, smooth by the torsor isomorphism, and nonempty by surjectivity. A point exists over a finite Galois extension $L/F$ by `exists_finiteGalois_point_of_smooth`. Its two pullbacks give the torsor cocycle for this cover. By `hasDimensionLEOne_of_quasiAlgClosed` and `IsTorus.cocycle_isTrivial_of_dimensionLEOne` the cocycle is trivial. The faithfully flat extension supplies an effective epimorphism, so `exists_section_of_isTrivial` descends a translated point to a section.

For a surjective group homomorphism $q$ over a scheme and a test point $b$ with C₁ field $F$, `lift_point_of_quasiAlgClosed` assumes that the pullbacks of the two groups and of the kernel are tori. The canonical kernel isomorphism identifies the pulled-back kernel with the kernel of the pulled-back homomorphism. The vanishing of torus cocycles and `torusQuotientRationalSurjectivity` now lift every $F$-point of the target. The base change equivalence expresses this on maps over $b$.

## Curves

For an integral curve over an algebraically closed field, `IsCurve.isQuasiAlgClosed_functionField` in `WeilConjectures.AlgebraicGeometry.Curve.Brauer` gives the C₁ property. Apply the field arguments at the generic point. In `FppfTorsor.exists_section_on_open` spread the section along the torsor projection, with the identity of the curve as the base map. In `lift_point_on_open` spread along $q$, taking the point to be lifted as the base map. In both cases `Scheme.PartialMap.ofFromSpecStalk` produces a domain containing the generic point and preserves the required equality on that domain.
