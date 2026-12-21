# Classical lift products on the imaginary axis

In Step 1 of the proof of AGIKMS, Theorem 6.5.1, pp. 114–115, Proposition 1.7.2 compares products of normalized intertwiners at imaginary exponents. The following two constructions link that use to the left translation correction of Appendix A.6 and to continuation on the mixed line.

For lifts $r,s,t$ of the first element, the second element and their product, `changeLift` induces the equivalence from $s(r\pi)$ to $t\pi$ supplied by the central correction. The identification acts pointwise on sections. Thus the final chart for the iterated translation is obtained by composing this equivalence with the final chart for the single translation. The middle charts are inverse.

`WeylValue.ProductOn.ofPadic` applies `PadicClassicalStatement` to the transports from the pullback by $t$ to the pullback by $s$, from there to the final parabolic, and directly from the pullback by $t$ to the final parabolic. The three scalars are the first, second and direct products of factors of the given Weil–Deligne pairs and rank-one fields, with the same self-dual measure. The proof uses the specified central character on the evaluations at $-1$. It evaluates same-Levi multiplicativity on the original parabolic and the two pullbacks by $r$ and $t$. It also needs conjugation for the operator between those pullbacks.

`Mixed.UpperSeries.Presentations.upperOfWeyl` obtains `TemperedValues` at each imaginary parameter from six presentations in one [`WeylSystemOn`](TemperedProductOn.md), using `NormalizedProductOnStatement`. It applies `Presentations.upper` with the same rational denominators and the mixed specialization theorem. This produces the `UpperLine` input to the classical diagram without requiring regularity of the dotted operator at the marked point.

The constructions are conditional on the stated multiplication and cocycle results. The first construction takes the classical paths, coordinates, central action and same-Levi data as inputs. The second needs a compatible system realizing the six operators at each imaginary parameter and the rational presentations on the full exponent space.
