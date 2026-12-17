# Isolating a rational class at one finite place

`IsKPSectionIsolationCut Ω t v S` requires the clopen conjugation-invariant
set `S` at the finite place `v` to contain the local image of `t`. Any
rational matrix with a conjugate in the adelic set `Ω` whose local image
belongs to `S` must be rationally conjugate to `t`.

For compact `Ω` and regular semisimple `t`, `exists_kpSectionIsolationCut`
constructs such a cut at any finite place. By
`generalLinearCompactClassFiniteness` there are finitely many representative
matrices to consider. Remove the target coefficient vector from the finite
set of their local characteristic coefficient vectors. The complement is
open and contains a clopen neighborhood of the target vector. Its preimage
under the continuous coefficient map is invariant under conjugation.
Membership of an eligible matrix forces equality of the local coefficients
with those of `t`. Injectivity of the field embedding gives equality over
the number field, so regularity of `t` gives rational conjugacy.

This provides the separation step for the powered class in the global
argument for Theorem 19 of Flicker and Kazhdan, *Metaplectic correspondence*.
