# Mixed weak approximation for rational general linear groups

`kpMixedProjection K n s` records the components of an adelic general linear group element at a finite set `s` of places of the number field `K`. The set may contain both archimedean and nonarchimedean places.

`denseRange_kpMixedProjection_rational` proves density after restricting to rational points. Project the dense scalar diagonal in `GlobalCompletionWeakApproximation` onto the selected components, filling unused archimedean components by zero to see surjectivity of the projection. Transport continuity of inversion through the identity ring equivalences to the fields used for local points. Then `denseRange_generalLinear_of_denseDiagonal` gives matrix density. The local homeomorphisms and `localGLEquiv_atPlace_rational` identify this diagonal with localization of rational group scheme points.

`kpMixedApproximation` extends a closed condition from truncated rational points to all points truncated to the same set. A finite induction constructs a continuous map from the selected local factors to the adelic group by multiplying single-place insertions. Its composite with the projection is truncation. Pulling back the condition now allows the density theorem to apply. This formulation is useful for extending invariance of continuous automorphic functions.
