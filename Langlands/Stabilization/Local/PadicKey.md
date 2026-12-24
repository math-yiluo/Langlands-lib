# Key hypothesis 1 and inversion at a finite place

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.3.5, pp. 1164–1165, apply inversion to a defect in the almost
compact invariant quotient. This module formulates (1), key hypothesis 1
and the first reduction over a nonarchimedean local field of characteristic
zero. The calculation works for each `Weighted.ComparisonInputs` and is
used for a proper twisted Levi $L$ in the ambient twisted space $G$.

## The two values

The comparison supplies the pinned local triplet, the Levi inclusion with
its measures, the invariant integral `C.invariant.integral` and the
endoscopic integral `C.E.integral C.stable`. The latter uses the Levi
transfers and their stable rows as in vol. 1, II.1.12, pp. 229–230, and
II.1.15, pp. 257–258. The index $e$ ranges over this family's elliptic
Levi data with auxiliary targets and matching transfers. The ambient
integrals take as argument the normalized orbital evaluation at a point
of the Levi. `Agrees` compares them on every Levi point strongly regular
also in $G$, namely `L.L.regular`.

Use the semisimple parameter map $q$ of the ambient tests and the set $X$
of exceptional parameters of the triple, empty in the ordinary cases.
These are parameters of the assertion. The domain `Epsilon.tests00` imposes
local vanishing at every member of $X$. For this domain `epsilonRow` is
$$
 \epsilon_L^{M'}(f)(\delta_1)
 = \sum_{\gamma}\Delta_{M'}(\delta_1,\gamma)\,z(\gamma)^{-1}
       I^L(\gamma,\omega,\epsilon_L(f)).
$$
The epsilon class is `Epsilon.epsilon` of the two indicated integrals in
`Weighted.sourceChart`. `Epsilon.Realizes`, the input from VIII.4.4,
pp. 974–978, identifies its values with $I_L^{G,E}-I_L^G$ and gives
uniqueness on the ambient strongly regular set. The sum over matching
rational conjugacy classes uses the neutral centralizer integral divided
by the index of the neutral subgroup. There is no twist determinant in
this sum. The other side uses `auxiliaryValue` with precisely the same
normalization on `L.constant laws f`, the actual Levi constant term.

`baseRows` has the subspace topology on the image of the strongly regular
auxiliary rows in the downstairs target. `KeyOne` asserts the existence
of a locally constant function $s_e$ on each such image satisfying, for
all lifts and all allowed $f$,
$$
 \epsilon_L^{M'}(f)(\delta_1)=s_e(\delta) f_L^{M'}(\delta_1).
$$
`Multiplies` is the assertion for a specified family. This formulation
uses the points with lifts, exactly the points on which (1) is evaluated.

## The reduction

`Covariance` preserves the proportionality equation for any fixed scalar
under a central change of lift up to geometric conjugacy and under a
normalized change of auxiliary data. `Inversion` gives the zero criterion
on almost compact classes using the chosen Levi transfers. Their image
condition is the geometric transfer input of I.5.7–8, vol. 1, pp. 132–138.
`DescentLaws` supplies the local Endoscopy results including determination
of the stable quotient by the matching rows.

`Reduction` assumes `Realizes` for this epsilon class and `Multiplies`.
For an allowed $f$, agreement holds exactly when every transferred constant
term is zero at each row whose multiplier is nonzero. Thus identically
zero multipliers give agreement throughout `tests00`, and on the full
test space if $X$ is empty. Existence and vanishing of the multipliers
and removal of a nonempty exceptional restriction are separate steps.
