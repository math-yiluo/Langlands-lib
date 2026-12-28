# One radical Haar measure for all rows of a Levi component

`UnipotentRadicalScaleMatrixStatement` gives a criterion for simultaneous
normalization of the parabolic measures. It is a derived comparison for
the measured induction pairing of Arthur, *A stable trace formula I.
General expansions*, §1 (1.4), (1.7) and §2, pp. 30–34. The choices of
quotient measures enter through the series ratios.

Assume the component kernel and radical scale test statements and the
latter's inputs on adjoint measures, detection, radical support, conjugacy,
orbital expansion, parabolic conjugacy and interpolation. Fix a Levi
induction $I$ with semisimple support, finite target and source unipotent
series $P,Q$ and integration data $D$. Assume the radical cells statement,
unipotent representatives in the target, smooth approximation on the Levi
and smoothness and compact support modulo the centre of all Levi tests.

Let $y$ be a source label, $i(y)$ its component and $J_y$ the rational
unipotent classes up to local conjugacy on the corresponding target
component. For $d\in J_y$, let $\ell_y(d)$ be its label in $P$, $e_y(d)$
its orbital basis index and $O_{yd}$ its orbital evaluation with the
measure from `componentRatios`. Write $m_y$ for the source orbital basis
index. The prescribed matrix entries on this component are
$$
 A_{yd} = (I.\mathrm{seriesMatrix}\ P\ Q)_{y,\ell_y(d)}
 = \frac{r_y}{r_{\ell_y(d)}} I.\mathrm{res}\Gamma(e_y(d),m_y).
$$

There is a label $s(k)$ over the identity conjugacy class in each source
component $k$. There are tests $t_{yd}$ with $O_{ye}(t_{yd})=\delta_{ed}$.
Evaluating the measured source orbit on the normalized average
`D.value` of $t_{yd}$ gives a nonnegative real number $c_{yd}$. It is
nonzero exactly when the induced parabolic measure for $D,y$ gives
nonzero mass to the conjugacy class of the corresponding height point.
Each row admits a column $b(y)$ with $c_{y,b(y)}\ne 0$. Put
$$
 q_k = A_{s(k),b(s(k))}/c_{s(k),b(s(k))}.
$$
The compatibility conditions are

* For each $y$, $I.\mathrm{res}\Gamma(e,m_y)$ vanishes for every unipotent
  basis index $e$ outside the image of $e_y$.
* Each $q_k$ is real and strictly positive.
* Every entry satisfies $A_{yd}=q_{i(y)}c_{yd}$.

Keep the parabolics and compact factors fixed. A family $eu$ realizes
all rows if its members are Haar measures and for every $y$ there exists
an `I.RadicalMeasure Q.P y` whose measure is the parabolic measure formed
with this family. This holds precisely when the compatibility conditions
hold and $eu_k=(\operatorname{Re} q_k)^+ D.du_k$ for all $k$, where the
positive part is taken in the nonnegative reals. Consequently there is a
unique realizing family exactly under those conditions. Compatibility
itself remains to be checked for a given induction.
