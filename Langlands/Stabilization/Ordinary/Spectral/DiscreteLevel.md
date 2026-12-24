# Restricting the adelic discrete recursion to a level

In *A stable trace formula I*, (7.11) sums over adelic proper classes,
whereas (7.12) uses only classes unramified outside the chosen places. The
comparison of unitary and discrete distributions on pp. 144–145 uses the
extension of the level test to the adeles. `InvariantInduction.Diagram.Placement`
records how a diagram of levels sits in a `DiscreteInduction.Diagram` for
this comparison.

`AtSite` identifies the global settings and the discrete systems. It gives
an extension by the prescribed outside units and an embedding of the level
indices preserving the elliptic coefficients. The placement identifies the
successors for those indices and requires the same shifts. `Compatible`
means that the two transfers commute with extension modulo the orbital
kernel of the adelic target, and that the omitted transfers vanish on the
extended tests. `compatible_of_match` gives a sufficient criterion for the
first condition using matching tensors in the adelic transfer system.

`proper_sum` reduces the adelic sum to the finite image of the level indices
using the zero transfers. For a retained index, `transferred_eq` uses the
lower kernel hypothesis `Lower` to evaluate the adelic residual through the
quotient. Hence the choice of representative does not affect that step.
Induction on the rank now gives `residual_eq`, since the ordinary traces
agree by the definition of extension. The quasisplit and remaining cases
give `endoscopic_eq`. Finally `Placement.induced_iff` substitutes these
equalities in the reduction for the difference between the unitary and
discrete distributions in `UnitaryInduction`.

These conclusions assume the placement, compatibility, lower vanishing and
ordinary level estimates where indicated. The last reduction also uses the
unitary tuples and their trace comparison at the given test. It leaves the
proper spectral expansion and the identification of coefficients in
(10.21)–(10.22) open.
