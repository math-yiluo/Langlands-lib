# Contraction of a weighted orbital sum on a chart

`RowContractionStatement` gives a single scale of the rescaling calculation
in `PrincipalContractionStatement`. It combines the finite class systems of
`Tempered.IsClassSystem`, the chart transporter criterion `ConjugacyChart`
and a comparison of centralizer volumes as in `OrbitalRatioStatement`.

Take a continuous twist on a locally compact second countable Hausdorff
group $G$ with Haar measure. Let $D$ have normalized centralizer and
quotient measures at the rational representatives of its rows. For row $i$,
$N_i$ describes exactly their union of twisted classes, without repetition.
Consider a chart $e$ from a finite-dimensional space $X$ over a
nonarchimedean local field $F$ to a group $H$ acting on $X$ compatibly with
scalars. Conjugation between chart values must be equivalent to transport of
the corresponding vectors by the inverse conjugator. Use a homomorphism
$\iota:H\to G$ and a lift $L$ on tests satisfying `OrbitLift`. Its support
can meet only twisted classes meeting the image of the original support,
and proportional ordinary orbit functions at chart points give proportional
twisted orbit functions at their images with the same constant. This covers
the identity lift and the tensor lift on group tests given by `TwistedFibers`
when the chart image is inside the fiber domain.

Choose $t\in F^\times$ and a region $U$ such that $U$ and $t^2 U$ lie in
the chart domain. Assume the twisted transporters between images of any two
points in $U$ are unchanged by this scaling. Require
$N_i(\iota e(x))\iff N_j(\iota e(t^2x))$ there. For representatives $y,z$
of the two rows transported to these respective points by $p,q$, assume
there is a set giving transported centralizer volumes $v,w$ (real volumes
as in `OrbitalRatioStatement`) with $w\ne 0$ and

$$
 \Delta_j(z) a v=c\,\Delta_i(y) w,\qquad
 a=|t|^d/(|t|^2)^{\dim_F X}.
$$

Here $c$ is common to all pairs. For **every** Lie test supported in $U$,
the sum for $j$ on the lift of the transported normalized dilation is $c$
times the sum for $i$ on the lift of the original chart test. The matching
of loci and factor identity are hypotheses, independent of the test.
