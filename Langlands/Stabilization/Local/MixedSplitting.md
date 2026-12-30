# Mixed splitting at a regular class

`MixedSplitting.Statement` combines the single-place calculation with the
mixed orbital evaluation in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.7.1–2, pp. 1225 and 1228–1229, especially (2)
and the argument immediately following it. It treats a **proper** global
Levi before summation over rational classes and Levi orbits.

`Expansion` uses the finite places in `V` together with every infinite place
of the number field. Its invariant and endoscopic values are the two full
sums over tuples of local Levi spaces in `SinglePlace`. It assumes compatible
measures and equality of the rows for each proper local ambient Levi as in
X.7.1. Actual splitting of the global distributions into these sums and
identification of their relative split components are separate inputs.

* `Removed` covers agreement of the full local rows at all places, as used
  for a larger Levi, and a second case for a Levi missing a conjugate of the
  selected one at two distinct finite places of relative cuspidality. In the
  latter case its ordinary finite rows are identified with orbital evaluations
  of the corresponding constant terms. In either case the two sums agree.
* `Selected` identifies both full rows and the ordinary bottom row at every
  place with those at the same rational regular class from `MixedDescent`.
  At each finite place the rows use the invariant and endoscopic weighted
  integrals and a Levi constant term. At infinity they use the ordinary
  weighted form, the endoscopic evaluation at the chosen decomposition and
  the supplied constant term. The difference of the sums is
  $-I^{\tilde M}(\gamma,h^f_V)$, evaluated by `Class.orbital` on `Infinity.h`.
  The sign comes from epsilon being endoscopic minus invariant.

For the selected Levi the hypotheses include finite comparison on the test
at inactive finite places and vanishing of the weighted difference at this
class at inactive infinite places. Activity is equality of relative dimensions
as in `SinglePlace`. The local descent that yields such comparison is left
explicit. There is no identification of relative rank with the absolute
split-component condition defining $V'$ on p. 1228.

`Inputs` collects the single-place and mixed evaluation results and the named
results used by the latter. As in `MixedDescent`, the finite maps must be
realized, the real links and density must hold, and the test has regular
support at a finite place and two finite cuspidality places. The finite test
lies in the allowed spaces of `FiniteEpsilon.Family`. The statement includes
existence and uniqueness of the real orbital evaluations. It does not assert
that every global class is regular or that the two cases exhaust arbitrary
Levi data.
