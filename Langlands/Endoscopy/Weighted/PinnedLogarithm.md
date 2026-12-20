# The logarithm and unit test in the pinned chart

`PinnedLogarithmStatement` combines the decomposition in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.2, pp. 141–142, with the
pointwise assertions used to restrict the integral in §4.4, pp. 144–145.
It uses the characteristic-zero field, integral model and exponential bound
of `TwistedLeviModel`, and the additional order conditions `ChartOrderBound`.
The choice of `PinnedField` fixes the meaning of compactness and finite order.

`HasExponentialDecomposition` collects the conclusions for the two chart
maps. `IsExponentialJordan` means that $Y$ is topologically nilpotent in the ambient
Lie algebra and $\delta=\exp(Y)\xi$ with commuting Jordan factors. The
exponential is specified by its series in all algebraic representations.
There is a unique such pair $(\xi,Y)$ for every compact point. Under
$\delta\mapsto x^{-1}\delta x$ the logarithm changes by $\operatorname{Ad}(x^{-1})$.
If the rational coordinate of the original point is in the Levi, the
unipotent factor has a unique logarithm there whose differential image gives
these ambient exponential coordinates.

Write $g$ for the unipotent factor. The neutral fixed group of the algebraic
action of $\xi$ exists. The inclusion of each `CentralizerPoint` is such a
presentation for its underlying point. For any presentation $k:D\to G$ of
the neutral fixed group, $D$ is connected reductive and $k$ induces a closed
embedding $f$ of rational points. The element $g$ has a unique logarithm
$Z$ in $D$, with ambient logarithm $dk(Z)$. Its stabilizer in $D(F)$ is
the inverse image of the full stabilizer of $\delta$. The ambient Lie lattice
contains $dk(Z)$ exactly when $g\in K$.

When $\xi$ belongs to the twisted unit, `HasLogarithmSupport` asserts that
the stabilizer of $Z$ is closed and maps into the stabilizer of $\delta$,
and that $x^{-1}\delta x$ in the twisted unit forces $x\in f(D(F))K$.
For **every** reductive integral model $N$ of $D$ with integral points
$f^{-1}(K)$, the lattice test for $Z$ is equivalent to $g\in K$ and
$$
  1_{\widetilde K}(f(d)^{-1}\delta f(d))
    = 1_{\mathfrak k_N}(\operatorname{Ad}(d^{-1}) Z).
$$
This formulation allows the same model to be used for the hyperspecial
position of the Levi and for the pointwise indicator.
