# Weighted orbital distributions with fixed support

`OrbitalStageStatement` is an analytic consequence of the compact finiteness used in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Proposition 8.2 on pp. 390–391 and §§9.2–9.3 on pp. 392–393. It provides the continuity needed to pass from products of local tests to limits with common compact supports.

Let $F$ be a number field and $G$ affine and locally of finite type with the canonical topology on its adelic points. Fix a `SemisimpleDatum` $r$, so the connected reductive inner forms have represented derived groups, the target derived group is simply connected and the reference section has a represented connected reductive centralizer and a represented centralizer in the derived group. Take adelic Haar measure and `RegularOrbitalMeasures` on the adelic locus of this geometric class, with right invariant centralizer Haar measures and compatible quotient measures. Fix any representatives $t_b$ of its adelic conjugacy classes.

For a compact subset $K$ of the adelic group, `orbitalStage` is the complex space of bounded continuous functions vanishing outside $K$ with the supremum norm. One finite set of classes contains the support of $b\mapsto O_{t_b}(f)$ for every $f$ in this space. For every complex weight $w$ on the classes, the map
$$
f\longmapsto\sum_b w(b)O_{t_b}(f)
$$
is a continuous linear functional on the space. The representatives and measures remain fixed as $f$ varies.
