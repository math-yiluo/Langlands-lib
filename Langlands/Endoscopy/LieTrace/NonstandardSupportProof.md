# Nonstandard support bounds from integral torus charts

`NonstandardSupport.nonstandardBounds` proves `NonstandardBoundsStatement`
for both orientations of a Levi triple. The proof applies
`nonstandardBoundsReduction` to `NonstandardSupport.toralCutoff` and
`NonstandardSupport.toralCompactness`. These prove `ToralCutoffStatement`
and `ToralCompactnessStatement` by comparing two descriptions of the
integrality of the same rational Lie algebra element.

## Comparing the character tests

Fix a pinning over an algebraic closure $K$ of $F$, a pinned toral parameter
$X$ and a rational element $y$ of its stable toral class. For a scalar $c$
we test whether $c X(\chi)$ is integral over the valuation ring of $F$ for
every character $\chi$. If $y$ also belongs to the class of $X'$, then
`StableToralClassProof.orbit_eq_of_mem` and `toralOrbit_eq_iff` relate the
parameters by a Weyl group element. This permutes the characters, so the
two tests agree (`integral_iff_of_mem`).

Now suppose $Y$ is a rational maximal torus chart for $y$. Its torus remains
maximal over $K$ by the centralizer criterion. Conjugacy of maximal tori
gives an isomorphism $\varphi$ from this torus over $K$ to the pinned one,
compatible with the inclusions up to inner conjugation. Extend the chart
tangent vector to $K$ and apply the differential of $\varphi$. Its character
values define a parameter $X'$. Compatibility of scalar extension and the
adjoint action with the tangent maps shows that $y$ lies in the class of $X'$.
For every character $\chi$ of the pinned torus, `Lie.characterValue_comp`
identifies $X'(\chi)$ with the chart value at $\chi\circ\varphi$. Pulling
back along $\varphi$ and its inverse proves that the chart test is equivalent
to that for $X'$, hence to that for $X$ (`chart_iff`). This comparison uses
no regularity assumption.

## Cutoffs and compactness

The conjugation witness in the definition of the stable toral class gives
the hypothesis of `torusCharts`, so every such $y$ admits a chart. Take
the clopen sets of `chartCutoff`, retaining rational conjugation invariance
and exhaustion by nonzero integral scalings. The comparison above converts
the membership criterion for the chart into the pinned criterion required
by `toralCutoff`.

For fixed $c\ne 0$, take the compact set supplied by `chartCompactness`.
If $X$ passes the scaled test, a chart for $y$ passes it too. The identity
conjugation places $y$ in its own stable class, so its rational orbit meets
this same compact set. This gives the uniform bound in `toralCompactness`.
