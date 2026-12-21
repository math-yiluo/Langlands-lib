# A sufficient invariant chart for the stable support bound

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.4.9,
pp. 92–94, study elliptic semisimple stable classes and the correspondence
used to localize the cuspidal equations in I.4.12, p. 100. The following
model isolates sufficient additional geometric hypotheses on the rational
charts. The existence of this model for particular data needs a separate
argument.

For a `LocalFamily`, `stableEssential` excludes all central translates of
stable classes meeting the ambient images of common regular points on the
listed proper auxiliary Levis. Both relevant and irrelevant restrictions
enter. The stable evaluation formula for restriction and covariance under
central translation and geometric conjugacy imply `stableEssential_of_ne`.
An evaluation of a cuspidal target family can only be nonzero on this set.

A `ClassChart` uses an ambient topological space $T$ with a closed locus
$\Omega$. It specifies a continuous invariant map on the rational source
and a continuous map on the downstairs points of each top datum. On
projected regular points the latter map is constant along rational
conjugacy downstairs and geometric conjugacy of lifts. All matches have
the same parameter. A matching point in `essential` and a top row in
`stableEssential` must each have parameter in $\Omega$. The maps and this
closed locus are assumptions. They need not distinguish all classes.

`ClassChart.label` retains the top parameter on $\Omega$ and returns
`none` elsewhere. For `support`, choose a compact set downstairs for each
component by `Stable.support`. By the constancy just described, a nonzero
stable evaluation has parameter in the image of that compact set. The union
of these images is compact by continuity and finiteness of the top data.
Its inverse image under the closed embedding $\Omega\hookrightarrow T$ is
compact and contains the labels of all nonzero regular evaluations of the
cuspidal family.
