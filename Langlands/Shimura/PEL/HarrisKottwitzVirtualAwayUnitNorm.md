# Quadratic norm lifting of an away unit

Write $F$ for the prime-to-$p$ finite adeles of the rationals, with $p$ a nonzero natural number. For a number field $T$, $d\in T$ nonzero and $a\in(F\otimes_{\mathbb Q} T)^\times$, `VirtualAway.awayBinaryLift` provides two elements $x,y$ of the same tensor algebra such that
$$x^2-(1\otimes d)y^2=a$$
after evaluation at all but finitely many rational places away from $p$.

This extends the integral quadratic norm argument of `Langlands.Global.FiniteAdeleQuadraticNorm` to an adelic right hand side. It supplies the cofinite part of the local norm comparison for the polarization change in Kottwitz, *Points on some Shimura varieties over finite fields* (1992), Lemma 18.1.

Split off the excluded places, extending the given unit by one there, and use the finite adelic tensor equivalence for $T$. Since the resulting element and its inverse are integral almost everywhere, it is locally a unit almost everywhere. At places where it, $d$, and $2$ are units, the integral binary norm lemma gives two integral coordinates. Fill the exceptional coordinates with zero. These families are finite adeles of $T$, and the completed tensor comparison checks their equation above each rational place outside the finite image of the exceptional set. Restrict back to the away algebra.
