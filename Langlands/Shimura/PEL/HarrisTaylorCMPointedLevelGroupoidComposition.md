# The direct-to-successive comparison of pointed groupoid pullbacks

This module compares pullback along a composite with successive pullbacks in the normalized level groupoid `CMLevelGroupoid` of the Harris CM moduli problem. The comparison is taken at each object, together with the pointed version used by the admissible pointed base category.

## Statements

Fix schemes `R → T → S` over `Spec F` by maps `c` and `b` with commuting structure triangles, and field points `t`, `r`, `s` of `R`, `T`, `S` with `t ≫ c = r` and `r ≫ b = s`. Fix the dual data of the three pullbacks and the finiteness, unit and additivity hypotheses of the aligned pullback functors `cmLevelGroupoidPullbackAlong`.

- `cmLevelGroupoidPullbackAlongCompApp` is an isomorphism, for every object `X` of the normalized groupoid over `S` at level `U`, from the aligned pullback of `X` along `c ≫ b` to the aligned pullback along `c` of the aligned pullback along `b`.
- `cmPointedLevelGroupoidPullbackCompApp` is the same isomorphism for morphisms `f : T ⟶ S` and `g : R ⟶ T` of `AdmissiblePointedBaseCategory`. It compares `cmPointedLevelGroupoidPullback (g ≫ f)` with `cmPointedLevelGroupoidPullback g` after `cmPointedLevelGroupoidPullback f`, using the commuting triangles, finiteness data, Lie naturality, torsion units, pair additivity and `pointedPullbackDualData` carried by the pointed bases and their morphisms.

Both are defined only objectwise. The module does not prove their naturality in `X` or the coherence laws of a pseudofunctor.

## Proof

The structure maps `q`, `v` and the points `s`, `r` are first replaced by the composites they are equal to. After that, the representative of the direct pullback is by definition the base change, along `c ≫ b`, of the representative of `X` moved to the point `t ≫ c ≫ b`. The rational `A`-actions of the direct and successive representatives are compared by `levelDataBaseChangeCompIso`, which is the canonical isomorphism `RationalAlgebraAction.pullbackCompIso`. `levelDataBaseChange_comp_multiple` shows that this comparison respects the polarizations with multiplier `1`, and `levelDataBaseChange_comp_witness` shows that it carries the level orbit of the direct representative to the level orbit of the successive one. Together these form a `PolarizedWeilLevel.LevelWitness`, which is a morphism of the full subgroupoid. Because the category is a groupoid, `Groupoid.isoEquivHom` turns that morphism into an isomorphism. The pointed version applies the unpointed one to the data of the admissible morphisms.

## Source

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.1, printed pp. 90–91 (PDF pp. 98–99), define the moduli problem through pullback of polarized abelian schemes with `A`-action and level structure. The source does not spell out that pullback along a composite agrees with successive pullback; it holds up to the canonical isomorphism of fibre products. This module records that canonical isomorphism for representatives of the Library's normalized classes.
