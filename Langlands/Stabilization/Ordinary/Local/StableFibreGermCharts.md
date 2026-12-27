# Stable fibres as local parameters for endoscopic expansions

Work over a nonarchimedean local field of characteristic zero. Fix a source space $M$ with germ centre $D$, parameter $p$ and central value $c$. A `StableFibres` on an auxiliary target provides a parameter $q$ downstairs which separates stable semisimple classes, is constant on removal of the unipotent part and is invariant under rational conjugation. The data include orbit representatives over each value. On the auxiliary space upstairs we read $q$ through the central projection.

`FibreGermMap` asks for a continuous closed map $d$ from the target parameter space to the source parameter space with finite fibres. For each regular target row and every rational match on its norm locus the source value must equal $d$ of the target value. The selected regular rows must determine the stable test quotient.

## Two applications

`StableFibreGermChartsStatement` gives the following conclusions under these hypotheses on each datum.

* When $M$ is a Levi of $X$, take `LeviTransfers` for the given inclusion and write $\Omega$ for `equisingularValues`, the values attained on rational equisingular semisimple classes. Then `LocalGermLifts` holds for the coordinate filters `equisingularNear` on the targets. The centre set for each $q$ is the full fibre $d^{-1}\{c\}$ and the permitted values are $d^{-1}\Omega$. This expresses the lifting conclusion in the target's own parameters. The name of the filter does not assert a geometric equisingularity criterion on the target.
* When $M$ is the ambient space, take any family of target data and for each a pair of linear maps $S,R$ from the dual of an orbital quotient to the target dual. Fix a filter $K$ on the input dual. Suppose that on every raw target test vanishing at all points above $d^{-1}\{c\}$, the evaluations of $S$ and $R$ agree eventually along $K$. The neighbourhood may depend on the test. Then `TargetGermCharts` holds using as top term the projection of $S-R$ to the local dual over $d^{-1}\{c\}$. This includes proximity of matching rows, detection by the selected rows and the testwise expansion with proper term $R$.

## Origin

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.6, pp. 268–270, use the stable expansions on the ambient targets before regrouping (4), and choose the components of (5) with matching semisimple support. The two conclusions isolate how parameter maps and locality on tests supply the filter and chart hypotheses for these steps. They apply in particular to the endoscopic side of Arthur, *A stable trace formula III*, §3, (3.3), p. 30. They leave open the construction of the maps, the geometric identification of the permitted target values, the required locality of the particular weighted integrals and the regrouping of proper terms.
