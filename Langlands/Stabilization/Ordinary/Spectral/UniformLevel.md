# A common finite level for archimedean transforms

In the separation argument of Arthur, *A stable trace formula III*, §4, pp. 44–46, one varies the archimedean multiplier while working with restricted tests. The following derived construction controls the places outside the chosen set during that variation.

Let $A$ be the central datum and $L$ a level with place set $V$ and compact open subgroup $K$ away from $V$. The submodule `ambientLevel L` consists of ordinary adelic tests $f$ such that

* $f(y)\ne 0$ implies $y^V\in K$, where $y^V$ is the part away from $V$,
* $f(yk)=f(y)$ for every $k\in K$.

These conditions apply on the full adelic group. Restriction to the norm-one group therefore gives `FitsLevel`. If the central domain is closed and the group scheme locally of finite type, `atLevel` takes the unique level representative of the central projection of this restriction. The existence result comes from `LevelCoverage`. Injectivity of `L.adelic` proves linearity, and `adelic_atLevel` identifies its image.

When $V$ contains the infinite places, $y^V$ depends only on the finite coordinates. Outside the allowed support the entire archimedean slice vanishes, so any linear operator applied to this slice still gives zero. Right translation by $K$ leaves the slice unchanged and fixes the infinite coordinates. These two observations prove `action_mem_ambient` for every operator satisfying `PreservesArch`. Its restriction `levelAction` thus iterates inside the same submodule, and induction identifies its powers with ambient powers.

Fix a compact open subgroup $U$ of the finite adelic group. Assume the central subgroup is preserved by retaining the coordinates in any finite set of places and setting the rest to the identity. For every sufficiently large $V$, `eventually_ambientLevel` takes $K$ to be `outsideLevel U V`. Compactness of the support controls its part away from $V$. Compactness of $U$ makes elements of this outside level lie in the original right invariance subgroup once $V$ is large enough. The eventual unramifiedness lemma supplies the character condition on $K$.

Consequently `eventually_common_level` gives a single such level at each sufficiently large $V$ for **all** powers of **all** the indicated operators applied to the original ambient test. The conclusion concerns the central projections after norm-one restriction. It requires no canonical choice of an ambient lift of a projected test.
