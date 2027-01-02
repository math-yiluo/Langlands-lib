# Comparing perturbed orbital sums

J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie
p-adiques* (1995), III.1–2, pp. 48–49, passes from the group to the Lie
algebra by exponential coordinates and dilation. The limit in III.2 involves
a sum over the Levis containing the initial Levi. This statement isolates the
change of quotient and the passage to the limit when one uses the group
coefficients from `ArthurWeighted` (Mœglin–Waldspurger II.1.2(2)).

Take a characteristic-zero nonarchimedean local field and untwisted Arthur
data `D`, with all larger twists trivial. `shiftLevi` chooses the heights of
the initial Levi for its own term and the specified larger heights for all
other terms. Use a point \(p\) in the initial Levi with Jordan data \(J\),
correction data \(Q\), and neutral centralizer mapped into the ambient group
as \(H\). For a split torus parameter \(t\), `liePerturbation` forms
\[
 S(t,Z,f)=\sum_L r_M^{L,\mathrm{Art}}(p,t)\,J_L^G(Z,f)
\]
using `equisingularLieJ` and its common quotient by the full rational
stabilizer \(K_Z\). The group sum \(A(t,\varphi)\) uses the trivial character
and the quotient by \(H\). The Haar measure of the ambient group is fixed.

`MatchesPerturbation` requires the chart image of \(sZ\) to equal the
ambient point of \(\mathrm{cen}(t)p\), with \(s\) a nonzero scalar. It also
requires \(K_Z\) to lie in the initial Levi and \(H\le K_Z\) to have finite
index with counting measure on the components, as in `Components`. Suppose
\(\varphi\) is the chart extension of the dilated test \(f\) at this scale.
The statement gives equivalence of absolute integrability term by term and
\[
 d_Z A(t,\varphi)= b(t,Z) S(t,Z,f),\qquad
 b(t,Z)=[K_Z:H]\,|D^G(\mathrm{cen}(t)J_s)|_F^{1/2}.
\]
Here the group discriminant uses the ambient image of the perturbed
semisimple part, and \(d_Z\) is `orbitalFactor Z`. The identity uses the
Lean integral convention even without an integrability hypothesis.

For a nontrivial filter of shifts with \(t\to 1\) off the root walls,
assume the matching conditions hold eventually and \(b\ne0\) eventually.
If \(d_Z/b\) tends to \(c\) and the group sum has a limit off the walls,
the Lie sum tends to \(c\) times `arthurWeightedJ`. This comparison leaves
open the construction of matching shifts, the discriminant asymptotics,
the group limit theorem and the identification of the chosen coefficients
with those for the unscaled nilpotent point in III.2.
