# Stable comparison with the measured singular normalization

`ArthurMeasuredLaws` compares two stable recursions in the untwisted
quasi-split case at $B=1$. It tracks the effect of the modification
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5(1)–(2), pp. 194–196, relative to II.1.2(2), p. 186.
The other inputs are the invariant subtraction of II.1.6, pp. 197–198,
the unit system observation of II.1.9, p. 212, and the stable
subtraction of II.1.10(8), pp. 217–218. Arthur's equations are those of
*A stable trace formula I. General expansions*, §6, (6.2)–(6.3),
pp. 83–84, with the centre index on p. 81. The comparison is derived
from these formulas. Local Theorem 1 on p. 86 is recalled for strongly
regular support in MW III.1.1, p. 314.

## Point terms

`PointMeasures.Presentation` uses orbital generators with the Levi
discriminant, coherent centralizer measures and the relations needed for
extension by linearity. The MW noninvariant row is `P.weighted g`.
The other noninvariant row is required to realize the limits of the
actual `ArthurData.arthurSum` on these same generators. Both point
formulas use the ambient square root discriminant, the same quotient
measure, and the half imaginary spectral parameter. Write
$e_p(f)=J^{\rm MW}_p(f)-J^{\rm Art}_p(f)$ for `arthurDifference`.

Under the centralizer string partition and character compatibility of
`ArthurResidualLaws`, `residualSum` tends to $e_p(f)$. Its formula is

$$
 \sum_K \left[(c\,r^{\rm Art}(t))_M^K-r^{\rm Art}(t)_M^K\right]
               J_K^G(tp,f).
$$

Here the subscript and superscript denote the regular value for that
Levi. The fixed family $c$ has bases $|n|_F$ at the positive multiples
$n\alpha$ of an indivisible restricted root, with residue-normalized
absolute value and exponent vectors given by the projected differences.
`ArthurBalance` implies $e_p(f)=0$ for every test. This keeps the
small-prime contribution of MW II, introduction, pp. 181–182, visible.

## Geometric inputs

For any finite expression $\delta=\sum_p u_p\,P_p$ in the orbital
generators, $\Delta(u,f)=\sum_p u_p e_p(f)$ equals the difference
of the two noninvariant rows. It is independent of the expression.
On stable geometric inputs in the specified subspace $H$, for any
solution of `ArthurStableData.Equations`, the difference of stable
values on the class of $f$ is

$$
 \Delta(u,f)-(L_{\rm MW}-L_{\rm Art})-(T_{\rm MW}-T_{\rm Art}).
$$

Each $L$ is the sum over proper Levis on the corresponding almost
compact tests. Each $T$ is the sum over proper elliptic parameters on
the transferred test, with reciprocal centre index.

Assume now `Matched` for the proper elliptic terms and `ProperLevis`
for the invariant subtractions. Equality on the stable part of $H$,
including the dual Haar line on the input and Haar line on the test,
is equivalent to vanishing of $\Delta$ for every presentation there.
It suffices that each such distribution have a carrying set whose
closure consists of points satisfying `ArthurBalance`. The formula
also applies without this sufficient condition and records the
remaining normalization terms. Existence of the charts and the
smaller-row identifications are separate from this comparison.
