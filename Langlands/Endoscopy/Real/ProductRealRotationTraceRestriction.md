# Determining a lift from a restricted trace density

For an oriented class $X$ and a unitary lift $U$ of its chosen representative, `HasTraceRestriction X U S c` requires a density $b$ on the whole connected slice. For every smooth compactly supported test, the product of the test and $b$ must be integrable and its integral must give the oriented trace at $-1$. Only the agreement of $b$ with $c$ is restricted to $S$, in the sense of almost everywhere equality for the restricted measure.

Under the inner type hypothesis, `ae_eq_of_traceIntegrals` identifies any two such global densities almost everywhere. Restriction then identifies their prescribed values. Twisting the lift by a character of the two signs multiplies the density by its value at $-1$, by `orientedTrace_twist`. Consequently `HasTraceRestriction.twist_iff` shows that a twist preserves the prescription precisely when the multiplier is one or $c$ vanishes almost everywhere on $S$.

Assume connected real points and a compact Cartan. Then `existsUnique_traceRestriction_iff` characterizes unique existence by existence together with failure of almost everywhere vanishing on $S$. Indeed the oriented discrete term supplies irreducibility and unitarity, so `twistEquiv` describes every lift once one exists. A multiplier of one at $-1$ fixes the lift. If $c$ vanishes almost everywhere on $S$, the sign character gives a distinct lift with the same restriction by injectivity of `twistEquiv`.

The argument is a consequence of trace separation and the two possible twists. It does not produce the global density or assume Haar measure. In particular, a null set cannot by itself determine the sign through this prescription.
