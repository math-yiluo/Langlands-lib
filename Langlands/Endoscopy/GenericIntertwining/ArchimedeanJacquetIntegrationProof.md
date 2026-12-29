# Integrating the graded equations

`jacquetGradingIntegration` uses the grading of `jacquetGradingExistence`.
Write \(\pi\) for the normalized smooth induction and \(J\) for the
continuous functional. By real linearity of `indLie`, the identity
\(J(d\pi(X)F)=\psi(X)J(F)\) passes from the generators to their real span.
In particular it holds for \(X=\operatorname{Ad}(w)Z\) with \(Z\) in
the minimal nilradical.

For such an \(X\), apply `hasLieDerivative_smoothInduction` to the
section \(\pi(\exp(tX))F\) and pair with \(J\) in the strong dual. The
one-parameter group law turns this derivative at zero into the equation
\[
 f'(t)=\psi(X)f(t),\qquad f(t)=J(\pi(\exp(tX))F).
\]
The proof of `scalar_flow` differentiates \(e^{-t\psi(X)}f(t)\) and
uses constancy to compare its values at zero and one.

Conjugation intertwines exponentials, and the grading identifies
\(e^{\psi(X)}\) with \(\chi(w\exp(Z)w^{-1})\). Thus the character law
holds on the conjugates of the generating exponentials of the minimal
nilradical subgroup. It passes to products by multiplicativity and to
inverses by applying the known law to a translated section and cancelling
a nonzero character value. `Subgroup.closure_induction` finishes the
argument using the radical identity in `GenericCell`.
