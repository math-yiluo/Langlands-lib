# Recursion equations, representatives and the torus case

For the system of orbital coordinates of `GeometricCoefficients`,
`CoefficientEquationsStatement` states five consequences of the
definitions in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VI.5.2 (p. 694) and VI.5.4 (p. 696).

* For every family of linear sections, the recursion
  \(d_i=A_i-T_i(d)\) at all quasi-split inner entries has exactly one
  solution, `stableWith` for those sections.
* At any entry, if the chosen `SA` is stable on every class of each
  immediate lower entry, the transfer sum evaluated on these same
  coefficients is independent of the sections.
* If this lower stability holds at every quasi-split inner entry,
  recomputing the entire recursion with arbitrary sections gives `SA`.
* The convention for the maximal term gives \(A^{\mathcal E}=A\)
  for a quasi-split inner entry.
* For a quasi-split inner entry whose group is a torus, the dimension
  of the simply connected cover of the derived group is zero and
  \(SA=A\).

The section statements express how stability of the lower terms
enters the recursion in VI.5.2. The last statement is the base case
of this recursion. Neither the maximal term identity nor the torus
calculation assumes stability. These conclusions concern the fixed
input system. In particular, invariance under a change of
hyperspecial levels is a separate question.
