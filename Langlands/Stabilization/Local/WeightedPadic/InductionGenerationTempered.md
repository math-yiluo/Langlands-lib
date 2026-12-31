# Tempered realization at every imaginary parameter

`Generation.temperedInduction` uses `normalizedExponentAnalyticTempered`
to compare normalized Jacquet exponents with analytic temperedness.
For a series `S` on a chart `C`, choose
the restriction equivalences and induction laws supplied by `S.induces`.
The Levi representation for the parameter $ν$ is `S.τ.imaginaryTwist C.d ν`.
It has the same vector space as `S.τ`. The formula `imaginaryTwist_apply`
identifies its action with the original action multiplied by the phase of
the Levi height. Thus the identity linear equivalence gives the required
identification on the inducing space.

`TemperedInduction.induced` now realizes the prescribed compact picture as a
tempered twisted representation. Its ordinary action is `S.action.ρ ν` and
its twisting operator is induced by `S.action.origin ν`. The twisted trace
therefore agrees by definition with `inducingTrace` at $ν$, and the identity
equivalence of ordinary representations identifies their fixed vectors.
