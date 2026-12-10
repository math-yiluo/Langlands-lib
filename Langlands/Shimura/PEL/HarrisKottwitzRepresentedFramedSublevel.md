# Represented morphisms from framed Harris sublevel lifts

Let a map from a connected admissible base to the Harris scheme at level
\(U\) have a polarized representative at the image of a chosen geometric point
of a new base. Suppose a frame in its \(U\)-orbit has a finer \(V\)-orbit
fixed by the image of the fundamental group of the new base.
`exists_representedCMFramedSublevelMap` gives a morphism from the new base to
the scheme at level \(V\). It specifies both the composite to level \(U\) and
the normalized class of the finer morphism at the chosen point.

`representedCMFramedSublevelMap` sends a polarized representative at level
\(V\), equipped with the determinant and numerical conditions, to the morphism
corresponding to its normalized class under `representedCMPointedHomEquiv`.
The theorem applies this definition to `framedSublevelPointLift`, which supplies
the pulled polarized object and the orbit of the pulled frame. The determinant
and numerical conditions come from `geometricFamilyPointPullback_classOf`.
Injectivity of `representedCMPointedHomEquiv` reduces the equality at level
\(U\) to `framedSublevelPointLift_forget`.
