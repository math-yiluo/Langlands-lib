# Testing a parabolic measure on one unipotent orbit

`UnipotentAdjointMeasuresStatement` gives an orbital criterion for the
measures used in the ordinary unipotent induction of Arthur, *A stable
trace formula I. General expansions*, §2, pp. 30–34. It uses the measure
ratio of §1, (1.4), and the adjoint pairing of (1.7).

Take finite series of rational unipotent classes on the target and the
Levi, integration data `D` for the Levi induction `I`, and target
unipotent representatives. Assume the smooth approximation property on
the Levi and that Levi tests are smooth and compactly supported modulo
the center. The assertion takes as inputs the results on radical support
and cells, conjugacy measures, orbital measure expansion and parabolic
conjugacy measures.

Fix a source label $y$ in the Levi series $Q$. Write $i$ for its global
component, $b$ for its orbital basis index and $j$ for the local target
component. Let $m_y$ be the series quotient measure and $r_y$ its ratio
to the orbital basis distribution. Form $\rho$ as `Parabolic.induced`
by pushing the orbital image of $m_y$ into the ambient Levi, taking its
product with the radical and compact Haar measures and then applying
$(l,u,k)\mapsto k^{-1}luk$. The compact measure is a probability.

The measure $\rho$ is finite on compact sets, invariant by conjugacy and
concentrated on `I.cells Q y`, the classes with open radical intersection.
For every ambient test $f$ write $C_i f$ for `D.value` on the component
$i$, including the positive half modulus. The following two integrals
converge absolutely and are equal, with $O_{m_y}$ denoting the ordinary
orbital integral against the given quotient measure.
$$
 \int f(j,a)\,d\rho(a)=O_{m_y}(C_i f).
$$

There exists a `RadicalMeasure` for this label with measure exactly
$\rho$ if and only if, for every $f$,
$$
 r_y\sum_p (\operatorname{ind}_\Gamma(b,p))(f)=O_{m_y}(C_i f).
$$
The sum is finite by the induction data. This comparison uses only one
orbital row at a time. It does not require an ambient choice of a Levi
representative agreeing with $C_i f$, or saturation of the constant
term relation. The adjoint identity itself remains a condition.
