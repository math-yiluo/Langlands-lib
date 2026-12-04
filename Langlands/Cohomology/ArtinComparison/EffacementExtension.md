# Effacement in the middle of an exact sequence

For a complex scheme \(X\) locally of finite type, a presheaf \(P\) of
\(R\)-modules on the small étale site of \(X\) is `EffacedAtComplexPoints`
when every section of \(P\) over an étale object \(U\), at every complex
point \(x\) and every point of \(U\) over \(x\), becomes zero on some étale
\(V \to U\) carrying a point over the given one.

`EffacedAtComplexPoints.of_iso` transports this property along an
isomorphism of presheaves.

`effacedAtComplexPoints_of_pointwise_exact` concerns a short complex
\(P_1 \to P_2 \to P_3\) of such presheaves that is exact at \(P_2\) after
evaluation at every étale object. If \(P_1\) and \(P_3\) are effaced at
complex points, so is \(P_2\). Given a section \(a\) of \(P_2\), first refine
so that its image in \(P_3\) vanishes. By exactness the restricted section
is the image of a section of \(P_1\), and a second pointed refinement kills
that section. The composite refinement kills \(a\).

This is the exact-sequence step in the proof of SGA 4, Exposé XI,
Lemme 4.5 (`sga4-1973-tome3-deligne-xvii-original-scan`, printed
pp. 75–77, PDF pp. 78–80).
