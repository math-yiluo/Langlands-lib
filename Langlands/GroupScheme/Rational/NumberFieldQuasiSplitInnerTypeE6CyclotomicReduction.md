# Cyclotomic descent for quasi-split inner E₆

`numberFieldQuasiSplitInnerTypeE6CyclotomicReduction` deduces vanishing
on every finite Galois cover of quasi-split simply connected absolutely
almost-simple inner \(E_6\) over a totally complex number field from
vanishing on its covers of degree two and three.

The given trivial star action makes the quasi-split group split by
`quasiSplitStarCriterion`. A split maximal torus remains split and
maximal after finite field extension. Thus the cyclotomic reduction
applies with the additional condition of admitting a split maximal
torus, and the same star criterion gives the inner hypothesis at
each prime step. `typeE6MaximalTorusCocycleOrder` and
`numberFieldTorusCocycleCyclotomicSplitting` supply the torus inputs.

`numberFieldTotallyComplexQuasiSplitInnerTypeE6Vanishing_of_trialitarian`
then applies the quadratic and cubic vanishing reduction. Its sole
premise is isotropy over totally complex number fields for simply
connected trialitarian \(D_4\), which gives the cubic splitting
isotropy of \(E_6\).

The restriction to inner forms follows the inner \(E_6\) argument in
Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994),
§6.8, Theorem 6.29, printed pp. 377–382 (PDF pp. 387–392).
[Chapter 6, Galois cohomology](https://www.sciencedirect.com/science/article/pii/S0079816908620711).
