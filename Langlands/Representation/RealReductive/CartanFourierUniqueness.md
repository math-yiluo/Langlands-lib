# Fourier uniqueness on a compact group times a vector group

`Langlands.RealReductive.cartanFourierUniqueness.{u,v}` proves
[`CartanFourierUniquenessStatement`](CartanFourierUniquenessStatement.md), the
Fourier uniqueness statement S14.8 of the
[real reductive groups design note](../../../notes/representation/real-reductive-groups-design.md).
The input is a continuous integrable function \(F\) on a commutative
topological group \(L \simeq C \times \mathbb R^k\) whose integrals against
inverse continuous unitary characters all vanish. The conclusion is pointwise
vanishing.

## Transport to product Haar measure

The hypothesis that characters distinguish nonidentity elements from the
identity implies pairwise separation by applying it to \(xy^{-1}\). The
evaluation map from \(C\) to the product of circles indexed by its characters
is continuous and injective, so \(C\) is Hausdorff. The proof equips \(C\)
with its Borel structure and chooses its Haar measure \(\nu\).

The product coordinates in the statement are composed with the continuous
linear equivalence from coordinate tuples to `EuclideanSpace ℝ (Fin k)`,
denoted \(E\). In those coordinates the product \(P = \nu \otimes
\operatorname{vol}_E\) is a Haar measure. The pushforward of the given Haar
measure along the isomorphism is Haar and hence a positive scalar multiple
of \(P\) by `Measure.isMulLeftInvariant_eq_smul`. Transport of the integrals,
pullback of characters, and cancellation of this scalar give a continuous
integrable function \(f\) on the product with vanishing coefficients for
\(P\). The characters used below are \((c,x) \mapsto
\chi(c)e^{2\pi i\langle x,w\rangle}\), for \(\chi\) a continuous unitary
character of \(C\) and \(w \in E\).

## Fourier inversion on the vector factor

For each \(\chi\), consider the partial integral
\[
G_\chi(x) = \int_C f(c,x)\chi(c)^{-1}\,d\nu(c).
\]
The integrand is integrable on the product because the character factor has
modulus one, and Fubini gives integrability of \(G_\chi\). Continuity follows
by currying the continuous integrand to a continuous map from \(E\) to
`C(C, ℂ)` and composing with the bounded integration functional on that space
with its supremum norm. Fubini identifies the Fourier transform
\(\widehat{G_\chi}(w)\) with the mixed coefficient for \(\chi\) and \(w\).
The transform is zero, so it is integrable. Mathlib's
`Continuous.fourierInv_fourier_eq` gives \(G_\chi=0\) at every \(x\).

## Density on the compact factor

For a fixed \(x\), all the compact coefficients of \(f(\,\cdot\,,x)\) now
vanish. The continuous linear functional \(g\mapsto \int_C f(c,x)g(c)\,d\nu(c)\)
vanishes on the characters, by testing the coefficients of their inverses.
Its kernel is closed. The theorem
`Langlands.HarmonicAnalysis.CompactCharacterCompleteness.span_topologicalClosure_eq_top`
gives density of the span of the characters in `C(C, ℂ)`, so the functional
also vanishes on the conjugate of the slice. The resulting integral of
\(\lvert f(c,x)\rvert^2\) is zero. This continuous nonnegative function would
have positive integral if it were positive at any point, because Haar
measure is positive on nonempty open sets. Thus every slice vanishes, and
transport back along the isomorphism gives \(F=0\).

The compact-torus model is N. R. Wallach, *Real Reductive Groups I*, Academic
Press, 1988, §7.A.4, printed pp. 277–281 (PDF pp. 297–301,
`wallach-1988-real-reductive-groups-i`). Formula (3) of §7.A.4.1 on printed
p. 277 recovers the value at the identity of a smooth torus function from
its character coefficients. The compact density argument here applies to
continuous functions on the compact groups in the statement. Mathlib's
Euclidean Fourier inversion supplies the vector-factor argument.
