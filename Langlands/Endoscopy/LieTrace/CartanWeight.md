# Logarithmic bounds on both Arthur weights

`CartanWeightStatement` is the implication from `CartanHeightStatement` to
bounds on `arthurOne` and `arthurTwo`. The one-variable estimate is the
fixed-Cartan case with \(Q=G\) of Waldspurger, *Une formule des traces
locale pour les algèbres de Lie p-adiques*, III.5, pp. 51–52.
There the polynomial bound in the heights follows from the definition
of the weight. The second estimate concerns the two-variable family
of V.1, p. 61.

Let \(F\) be a nonarchimedean local field of characteristic zero with its
residue-normalized absolute value. Fix untwisted Arthur heights for the
given Levi, a regular semisimple \(x\) whose rational stabilizer lies in the Levi,
and a compact set \(K\) in the Lie algebra. For regular \(z\) in the Cartan
of \(x\), assume that \(\operatorname{Ad}(g^{-1})z\) lies in \(K\), and
for the two-variable bound assume the same for \(h\). A common bound on
both weights in absolute value is
\[
 c\,\max\{1,-\log|D^{\mathfrak g}(z)|_F\}^{n},
\]
with \(c>0\) and \(n\) a natural number independent of \(z,g,h\).
The same compact set suffices for two tests by taking a union.

The geometric deduction here uses the projected convex hull formula
`Langlands.Endoscopy.Weighted.weightHull`. Subtracting opposite chamber
heights to form the pair increases
the diameter by at most the sum of the two diameters. Projection does
not increase distance. The volume of either convex hull is therefore
bounded by that of a ball whose radius is linear in `logScale`.
This file states the implication without proving it.
