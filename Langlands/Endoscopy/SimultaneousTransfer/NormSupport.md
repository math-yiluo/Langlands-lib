# Compact control of the norm correspondence

`LocalMatching.BoundedNorm` is a geometric compactness hypothesis for
the local transfer problem of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, I.2.4 (pp. 34–35) and I.4.11(i) (pp. 95–96).
For each compact set of rational source points, it requires one compact
set of rational target points meeting the geometric class of every strong
target related to some point of the source set. Both compact sets are
allowed to contain singular elements. This condition is introduced here
as a sufficient bound and is assumed in the support theorem.

`supported_match` shows that a nonzero matching sum requires a rational
match in the actual nonzero set of the source test. Otherwise every
weighted orbit function entering the sum vanishes, by invariance of the
matching relation under rational conjugation.

In characteristic zero `mem_projectedClass` identifies the projected
geometric class of a strong auxiliary row with all rational points of
the geometric class downstairs. Lift a geometric conjugator. Its Galois
differences project to stabilizer elements downstairs. The target point
is regular, so `Auxiliary.fixes_of_project_fixes` puts these differences
in the stabilizer upstairs. Hence the conjugated auxiliary point descends,
and its projection is the prescribed rational point.

`BoundedNorm.support` applies the bound to the compact support of a source
test. By the two preceding results, each nonzero row has a projected
class meeting the compact target set. Those intersection points are
rationally matched, by invariance under geometric conjugation in the
target. Thus one can intersect the compact set with the closure of the
matched locus while retaining this property.
