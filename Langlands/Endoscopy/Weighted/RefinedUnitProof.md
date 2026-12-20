# Proof of the simply connected refinement of the centralizer integral

The theorem `refinedUnit` proves `RefinedUnitStatement`, the passage from
(3) to the sum of integrals in (4) of Waldspurger, *Le lemme fondamental
pondéré tordu*, §4.4, with the discriminant and component factors removed.
Notation is that of the page of `RefinedUnit`: $T=D_X$, $a_c$ is the image
in $r(R)$ of the transporter of the class $c$ of `SCOrbitIndex π X₀`
(`RefinedUnit.rep`), and $y_c=\operatorname{pr}(a_c^{-1}X)$.

The proof applies `CentralProjection.doubleCosetMeasure` to the ambient
group $D$, the covering map $j$, the subgroups $r(R)\supseteq T$, the finite
index type `SCOrbitIndex π X₀`, the representatives $a_c$ and the subgroups
$H_{y_c}$ of $H$. Its hypotheses are supplied as follows.

- $T\subseteq r(R)$, continuity of $j$, normality of $j(H)$ and
  `GeneratesModuloCover j r.range` are hypotheses of the statement.
- `RefinedUnit.doubleCosets` gives exactly one $c$ for each element of
  $r(R)$ with a decomposition $t\,a_c\,j(h)$, $t\in T$ and
  $j(h)\in r(R)$.
- `RefinedUnit.chartStabilizer`, from the equivariance of
  $\operatorname{pr}$ and its injectivity on the $D$-orbit of $X$,
  gives `IsStabilizer j T (stabilizer H (y c)) (a c)` for each $c$, hence
  the chart $h\mapsto a_c j(h)$ from $H/H_{y_c}$ to $D/T$.
- The matched Haar measures on the charts are hypotheses of the statement.

The last conclusion of `doubleCosetMeasure`, applied to the integrable
restricted integrand, writes its integral against $\nu$ as the sum over $c$
of the integrals of its pullbacks along the charts against $\nu'_c$. For
each $c$ the constant $\omega(e(a_c))$ is moved inside the integral, and
the two integrands are equal at every point by `RefinedUnit.onChart`. Its
hypotheses are the unit test comparison along the orbit, the triviality of
$\omega\circ e\circ j$, the left invariance of $v$ under $e(a_c)$, which
holds because $a_c=r(b)$ for the transporter $b$ (`scOrbitTransporter`),
and the description of the weight $w_c$ on $H/H_{y_c}$.
