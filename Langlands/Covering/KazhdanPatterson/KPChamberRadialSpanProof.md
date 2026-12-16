# A uniform majorant for chamber constant terms

`kpChamberRadialSpan` applies `finiteRadialSpan` to the maximal constant terms chosen by a `TraceChamber`. This is an internal consequence of the chamber remainder estimate and right translation of smooth functions. The compact factor and the finite-dimensional span are hypotheses.

First, right translation preserves `TraceSmooth` with the same exponent. The proof conjugates each enveloping operator by the inverse infinite component and uses submultiplicativity of adelic height. At a fixed quotient point, the main term varies continuously with the translation. For a chosen root this follows by evaluating a continuous constant term at the translated representative. Rational invariance descends from the quotient. The case without a root is constant zero.

For the radial family at $x$ and $y$, translate by $t(x)^{-1}y$. At $y=t(x)u$ the translation is the fixed element $u$. The bounded remainder estimate for this translate controls the main term by a constant plus the norm of a continuous square-integrable function, since right translation preserves the measure. The finite span criterion now gives a common majorant uniform for $y$ in the compact set containing the image of $t$. Taking $y=t(x)$ recovers the original main terms.
