# From the two link identities to the exterior comparison

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.4.4, pp. 976–977, use compact support of the two compact variants to
control the defect away from a compact region. `EpsilonExteriorStatement`
connects this argument with the geometric construction in `EpsilonMap`.

The interval of Levi spaces is indexed by `L`. Its bottom is the Levi of
interest and its top is the ambient space. `LinkPair` contains the two
link identities of VIII.4.1 and the equalities for lower pairs needed to
subtract them. `RegularLinks` identifies the bottom ordinary functional
with orbital evaluation on each regular index in `V` and both top forms
on compact classes with the weighted forms used for the local germs.
It assumes the support statements of VIII.1.9 and VIII.3.9, that the
supports for these regular indices lie over their semisimple parameters,
and invariance of the parameter under the action used for saturation.

Under these assumptions `ExteriorStatement` gives `Away` with
$\theta={}^c\theta_M^G-{}^c\theta_M^{G,\mathcal E}$. The sign is that of
`LinkPair.DefectFormula`, as discussed in `WeightedDifference`. The compact
region in the parameter space may depend on the input. The second conclusion
is `Realizes` for this same comparison map. In particular the difference
between $\epsilon$ and $\theta$ on the exceptional vanishing subspace is
a linear compact correction. The named hypotheses include the ordinary
Shalika laws at both levels, orbital quotient separation, the weighted
difference and compact class statements, and the local germ, patching,
evaluation and construction statements. `GeometricData` provides the
geometric inputs described in `EpsilonMap`.

`DiagonalStatement` covers equal input forms, in particular the full Levi
with identical orbital evaluations. In this case `epsilon` is identically
zero by its definition.
