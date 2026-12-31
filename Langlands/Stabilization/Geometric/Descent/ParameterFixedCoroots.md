# The coroot set of a neutral point centralizer

The comparison of Arthur, *A stable trace formula II. Global descent formulas*, §3, pp. 32–34, uses two conditions on a coroot. One is membership in an endoscopic coroot system. The other is that the corresponding root take the value one at the semisimple point. `fixedCoroots i t` expresses the latter condition using an actual root datum of the torus inclusion `i`. It quantifies over data so that the resulting set uses no chosen indexing.

`NormalizerActsIn.coroot_eq` compares two indices with the same root in groups whose normalizer actions lie in a common finite group. The product of the two reflections has finite order, so their integral functionals agree by `eq_functional_of_finiteOrder_reflections`. Perfectness gives equality of coroots. This complements `NormalizerActsIn.root_eq` in the opposite direction.

`NormalizerActsIn.fixed_eq` uses the first comparison to identify `fixedCoroots` with the actual coroot range of a second group whose roots satisfy precisely the point condition. `NormalizerActsIn.fixed_inter` starts with two actual coroot ranges $D\subseteq C$. For a coroot in $D$, the two corresponding roots agree by the opposite comparison. Thus the point test on $D$ selects its intersection with the set selected on $C$.

`CommonDatum.neutral` applies the first result to a connected reductive group in characteristic zero and a split maximal torus. Its factor in the neutral centralizer is still maximal, and the normalizer action is contained in the same finite group by functoriality. Root datum existence for this new torus and `neutralTorus_roots` give exactly `fixedCoroots` as its coroot set.
