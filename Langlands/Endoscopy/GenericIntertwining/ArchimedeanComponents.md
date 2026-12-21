# Two open cosets and right derivatives

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §§1.2–1.3, uses the decomposition of the full
even orthogonal group by the special orthogonal group and a splitting
involution. The following construction applies also to any such open subgroup
in a topological group. For the orthogonal application the subgroup is all of
$\mathrm{SO}(F)$, which can itself have several real components.

`SmoothModel.Component H G` records an open embedding $i$, an involution
$\epsilon$ outside its image, the covering by the two left cosets, and the
automorphism $\tau$ induced on $H$ by $\epsilon$. `chart b` denotes
$h\mapsto\epsilon^b i(h)$. Cancellation and the exclusion of $\epsilon$ from
the subgroup give uniqueness of the two coordinates. Thus `glue` on pairs of
functions is inverse to restriction. The covering is by open embeddings,
so continuity can be checked on both charts.

For any family $\gamma$ of one-parameter subgroups of $H$, `smooth_iff`
gives the same test for `RealReductive.IsSmoothAlong` with respect to
$i\circ\gamma$ on $G$ and $\gamma$ on $H$. Right multiplication by
$i(\gamma_X(t))$ stays in the chart and just multiplies $h$ by
$\gamma_X(t)$ on the right. Hence the families of continuous derivatives in
the definition restrict and glue, preserving every derivative equation.
`derivative_chart` proves the corresponding formula by induction on the word
of derivatives for the iterated `deriv` operation itself.

`SmoothFamily` asks that each such word give a jointly continuous function of
the parameter and group variable. `family_iff` proves this property equivalent
to the two separate tests by taking products of the charts with the identity
of the parameter space. For smooth functions on a locally compact Hausdorff
group this is the joint continuity test for the compact-open topology on
all derivatives. The lemma concerns the test directly, without a local
compactness hypothesis or any parabolic covariance condition.
