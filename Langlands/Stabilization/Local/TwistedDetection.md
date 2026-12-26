# Common regular detection and finite interpolation

This is a derived refinement of the local interpolation in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.4.4(2)–(3), p. 976, using the ordinary Shalika germ of
vol. 1, II.2.1–2, pp. 259–261.

Use the normalized source evaluations on the twisted Levi, with their
given neutral centralizer measures, discriminant factors and character.
Let $p$ denote the invariant parameter of `Coordinates` and $V$ the
regular Levi indices also regular in the ambient space. Over any open
set of parameters, vanishing of an orbital class on $V$ implies vanishing
at every regular Levi index there. Thus $V$ detects the quotient of
test classes near any set of parameters. This localization uses clopen
cutoffs and Levi separation and requires no continuity of the normalized
values as the measures vary.

`Twisted.TwistedDetectionStatement` assumes the dimension and support
statements of `TwistedDimension` and `TwistedSupport`. Fix a parameter
$y$, let $Q_y$ be the local test quotient and let $g_y$ be the chosen
ordinary Shalika projection. Given any regular neighbourhood $W$ in the
filter over $y$ and any set $S$ in the filter `nearClasses` at $y$,
one can choose a single finite $P\subset W\cap V$ with

$$
|P|=\dim_{\mathbb C} Q_y,\qquad
\operatorname{span}\{\delta_i:i\in P\}\subset S,\qquad
g_y(\operatorname{span}\{\delta_i:i\in P\})=D_y.
$$

Here $\delta_i$ is normalized evaluation at $i$, and $D_y$ is the
space `sourceOver` for the semisimple fibre of $y$, including the
commuting unipotent parts. The set $P$ works simultaneously for all
distributions in $D_y$. The finite selection comes from extracting a
basis of projected evaluations in the local dual.
