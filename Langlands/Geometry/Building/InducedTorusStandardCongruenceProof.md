# First congruence subgroups of standard models of induced tori: proof

The theorem `Langlands.Geometry.Building.inducedTorusStandardCongruence`
proves exactly `Langlands.Geometry.Building.InducedTorusStandardCongruenceStatement.{u}`
for an arbitrary universe `u`, with no premise beyond those of the statement.

Let \(F\) be a nonarchimedean local field, \(K=\texttt{inertiaFixedField}\ F\)
and \(\mathcal O=\texttt{fixedFieldIntegers}\ F\). For an affine commutative
\(K\)-group scheme \(S\) with a torus proof `hS`, a depth \(r\ge 0\), and an
integral model \(M\) of \(S\) over \(\mathcal O\), the theorem assumes that
\(S\) is induced (`IsInducedTorus S`), that \(M\) is smooth, and that
`M.integralPoints = localTorusFiltration F S hS r`. It concludes
`M.congruenceSubgroup = localTorusFiltration F S hS (r + 1)`. All residue
characteristics, including two, and wildly ramified induced tori are covered.

## Proof

The proof applies `inducedStandardCongruence` from
`Langlands.Geometry.Building.TorusFiltration.InducedStandardShift`, which has
the same hypotheses and conclusion. That theorem writes the standard subgroups
with the torus proof `hR.isTorus` derived from `IsInducedTorus`. Since
`IsTorus S.toGrp` is a proposition, this proof and the arbitrary `hS` of the
statement are definitionally equal, so the conclusion matches without
rewriting.

The proof of `inducedStandardCongruence` has two steps.

1. A model realizing the shift. `inducedTorusWeilDecomposition` identifies
   \(S\) with the Weil restriction of \(\mathbf G_m\) from a finite product
   of intermediate fields of a finite Galois splitting extension, transported
   into the separable closure. The coefficient model
   `InducedTorusShallow.depthModel` at depth \(r\) is smooth
   (`depthModel_smooth`), and `depthModel_congruenceSubgroup` shows that its
   first congruence subgroup is the integral-point group of the same model at
   depth \(r+1\). Changing the generic identification transports integral
   points and congruence subgroups along the induced map on rational points.
   The integral points are the standard subgroup at every depth: at positive
   depth by `depthModel_integralPoints_positive` together with
   `localTorusFiltration_eq_geometric_of_induced` and functoriality of the
   geometric character congruences; at depth zero by `inducedTorusIwahori`,
   `IntegralModel.integralPoints_le_characterValuationKernel` and
   `mem_depthModel_zero_of_coordinate_valuation`.

2. Independence of the smooth model. If the integral points of a smooth
   model lie in those of a second model,
   `Langlands.BruhatTits.IntegralModels.exists_hom_of_map_integralPoints_le`
   with `IntegralModel.smoothHomExtension` extends the generic identity to a
   homomorphism from the smooth model to the second one. Such a homomorphism
   carries the first congruence subgroup into the first congruence subgroup
   (`IntegralModel.Hom.map_mem_congruenceSubgroupAt` at level one, with
   `IntegralModel.congruenceSubgroupAt_one`). Both \(M\) and the model of
   step 1 are smooth with equal integral points, so applying this in both
   directions gives equal congruence subgroups.

## Source

Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*
(Cambridge University Press, 2023), Proposition B.3.6(3), printed
pp. 658–659 (one-based PDF pp. 689–690). The smooth extension used in
step 2 is their Corollary 2.10.10 with Remark 2.10.19, printed pp. 123–124
and 127 (PDF pp. 154–155 and 158). The route through coefficient pair
models is the Library's implementation and differs in presentation from the
source, which computes levels \(\lceil er\rceil\) and \(\lceil e(r+1)\rceil\) on
each Weil restriction factor of ramification index \(e\).

- Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`
- SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`
