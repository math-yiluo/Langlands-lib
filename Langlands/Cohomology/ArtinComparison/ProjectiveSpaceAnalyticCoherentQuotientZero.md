# Finite free analytic quotients on the projective point

`ProjectiveSpaceAnalyticCoherentQuotientZeroStatement` asserts that a finite-type
holomorphic module on `ℙ⁰(ℂ)` admits an epimorphism from the analytification of
a finite free algebraic module. The theorem `projectiveSpaceAnalyticCoherentQuotientZero`
proves this proposition. Coherence implies finite type and a finite free sheaf is
finite locally free, which gives `projectiveSpaceAnalyticCoherentQuotient_zero`.

The projection `ℙ⁰_ℂ ⟶ Spec ℂ` induces an isomorphism of complex point spaces, so the
source has exactly one point. Finite type gives finite generating sections on an
open that contains this point. This open is the whole space. Restriction to its
slice is an equivalence of categories of module sheaves, since the slice is over
a terminal object and its coefficient sheaf is the restriction of the original
one. The equivalence takes finite free sheaves to finite free sheaves and reflects
epimorphisms. Hence the local generating epimorphism yields a global one.
Analytification, as pullback of modules, identifies the algebraic free module's
image with the analytic free module of the same rank.

This is the case of dimension zero in J.-P. Serre, *Géométrie algébrique et
géométrie analytique*, Ann. Inst. Fourier 6 (1956), n° 16, Lemme 8, p. 24.
Literature ID `serre-1956-gaga`, SHA-256
`9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`.
