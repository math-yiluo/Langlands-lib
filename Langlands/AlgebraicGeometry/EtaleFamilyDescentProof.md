# Descent of locally realizable assignments

`Langlands.AlgebraicGeometry.etaleFamilyDescent` proves
[EtaleFamilyDescentStatement](EtaleFamilyDescent.md). The proof constructs
sections on the base first. It then uses a chart through each geometric
point to show that the section values really are evaluations of germs.
This gives the descent step for the component sheaves motivating the
statement in Ngô §5.5.

## Small groups of sections

Write $L(U)$ for `locally R U`. A lift $t$ of a geometric point $p$ to
$U$ gives an object of the cofiltered category of pointed étale
neighbourhoods of $p$. Two arrows into $(U,t)$ have a common refinement
with equal composites (`refine_lifts`). Refining a local witness for an
assignment along a test morphism and using `Stable R` proves that $L$
is stable under restriction. Composing two successive neighbourhood maps
shows that an assignment locally in $L$ belongs to $L$
(`locally_of_restrictions`).

For a representing chart $f:Y\to X$ and a test $V\to Y$, let $V_X$ be
its composite test. The additive map `chartValues` on assignments on $V_X$
is injective. Indeed, each geometric lift into $V_X$ gives a point on $Y$
by composition with $V\to Y$, and evaluating there recovers its value.
Hence $L(V_X)$ is the inverse image of the range of the chart's section
evaluations. This makes it a subgroup. Its elements inject into that
range, which is small because the chart section group is small
(`chart_group`).

For each underlying point $x$ of $U$, choose a representing chart through
its image and take $g_x:D_x=U\times_X Y_x\to U$. The pullback has a
point over $x$ by `Scheme.Pullback.exists_preimage_pullback`. Every
geometric lift into $U$ with image $x$ therefore lifts along $g_x$ by
`Scheme.exists_fac_of_etale_of_isSepClosed`. The two locality facts give

$$
L(U)=\bigcap_{x\in U} (g_x^*)^{-1} L(D_x).
$$

In particular $L(U)$ is a subgroup, and restriction embeds it in the
small product $\prod_{x\in U} L(D_x)$ because the lifts detect all
values (`assignment_group`). This uses only the underlying points as
indices even if the prescribed groups $A_p$ live in a larger universe.

## Gluing

`Shrink.addEquiv` gives a small copy $F(U)$ with an additive injection
$j_U$ into assignments and image $L(U)$. In `presheaf_of_sections`,
restriction lifts through these injections. Injectivity proves additivity
and the functor laws.

`sheaf_of_sections` checks the sheaf condition after forgetting to sets.
Given a matching family on a covering sieve and a geometric lift into
$U$, `jointly_surjective` gives a lift through an arrow of the sieve.
Evaluate the family there. Comparing with any other such lift on a common
pointed refinement shows that the resulting assignment restricts along
every arrow of the sieve to the corresponding family member's assignment.
It therefore belongs to $L(U)$ and has a preimage in $F(U)$. Injectivity
of the local evaluations gives the amalgamation equations. Evaluating any
amalgamation at the chosen lifts recovers the same assignment, proving
uniqueness.

## Comparison and stalks

`compare_chart` works for any sheaf $F$ with natural additive injections
$j_U$ of image $L(U)$. On $V\to Y$, the injection $j_{V_X}$ followed by
`chartValues` and the chart evaluation `values d V` have the same image.
Thus `iso_of_common_image` gives an additive isomorphism of section groups.
Naturality follows by applying the injective chart evaluation to both
composites and using compatibility of germs with restriction. This yields
an isomorphism $i$ from `EtalePullback.restriction` of $F$ to the chart
sheaf $G$.

For $p$ on $X$, choose a chart through its image and lift $p$ to $q$ on
$Y$. In `chart_stalk` the equivalence is the composite

$$
F_p \longrightarrow (F|_Y)_q \xrightarrow{i_q} G_q \xrightarrow{d_q} A_p.
$$

The first arrow is the inverse of
[`restrictionSheafFiberIso`](../Geometry/EtaleRestrictionStalk.md),
which uses cofinality of pointed chart tests. Its germ formula and
naturality of germs under $i$ identify this composite on chart tests
with the values given by $j$. For a general lift to $U$, pull back to
$U\times_X Y$ using that lift and $q$. Projection recovers the original
lift, so the formula holds for every germ (`stalk_from_chart`). Choosing
these equivalences for all $p$ gives `values e U = j U`, hence
`RepresentsFamilies`.

Finally, for any global realization use `values e` itself as $j$ in
`compare_chart`. This works on every representing chart. If two
isomorphisms satisfy `RestrictionAgrees`, their sections have equal chart
evaluations and hence coincide. Extensionality gives equality of the
isomorphisms.
