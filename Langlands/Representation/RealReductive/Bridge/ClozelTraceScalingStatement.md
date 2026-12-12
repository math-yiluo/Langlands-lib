# Scaling both inputs to Clozel's trace

`ClozelTraceScalingStatement` states that `HasTrace action μ f B t`
implies `HasTrace action μ (fun x => a * f x) (b • B) (a * b * t)` on any
complex Hilbert space, with arbitrary complex scalars and the same measure.

This auxiliary implication comes from linearity of the vector integral and
operator trace in `ClozelRealPlace.HasTrace`. It accounts for the scaling of
the test and the intertwiner in the Lefschetz trace formula of Clozel–Labesse
(1999), Appendix A, printed p. 120, and covers the untwisted case `B = 1`,
`b = 1` used for Clozel (1991), Corollary 3.11, printed p. 118.
