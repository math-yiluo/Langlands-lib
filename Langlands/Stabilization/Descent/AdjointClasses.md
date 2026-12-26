# Adjoint conjugacy and the level condition

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.3.2 (4), p. 789, uses invariance of the test
$S(\mathcal X,\tilde K)\subseteq V$ under conjugation of the outside levels
by $G_{\rm AD}(F_v)$. `AdjointClassesStatement` isolates this ingredient
using the intersection criterion of VII.1.6 (i)–(ii), p. 761, and VII.1.9,
p. 767.

For a twisted space in rational origin coordinates over a characteristic
zero field, `classesMeeting` is the set of semisimple stable classes having
a representative in the indicated subset. As in `ParameterReduction`,
`AdjointConjugate` uses a geometric lift $g$ with $g\sigma(g)^{-1}$
central for every Galois element. Twisted conjugation by this lift must
carry the extended first set onto the extended second set. The first
assertion says that such sets meet the same stable classes. It is a local
form of the argument in VII.3.2 (4), generalized to any rational subsets
with this property. Rationality of both endpoints matters for the twisted
centralizer condition.

`Outside.GoodAt` varies the subsets at omitted finite places while keeping
all parameter coordinates fixed. It requires the same unit and reduction
tests as `Outside.GoodLevel` and asks for a representative of the prescribed
local parameter in each subset. The second assertion says that this test
is equivalent to `GoodLevel` for any family of subsets adjoint-conjugate
to the original levels. This is a comparison of the level conditions
alone. No identification of test spaces, descent data or unipotent
coefficients between different realizations is asserted.
