# Stable Lie evaluations under central projection

After (21) in §6.3 of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, pp. 172–173, two stable evaluations are transferred
to simply connected covers. The two projections of §5.7 (pp. 157–158)
are used here with a positivity condition on the argument. This
condition controls the lattice test on the central component.

## The values being compared

`LieEvaluation` selects a node in a `StableTower`. At every node it
uses `LieSumData` and its `Measures`, including the centralizer Haar
measures and compatible quotient measures. `raw` is the class sum with
trivial character. `value` applies stable subtraction before evaluating
at the selected node.

`Presents` allows a different indexing of these sums. Related nodes
have matching proper parameters with the same indices and related
children. The selected nodes are related and the ordinary class sums
agree on related nodes. `LieEvaluation.value_eq` applies
`StableTower.transport` with multiplier one. In particular the
comparison does not require the input to identify any stable values.
For `BarredLieRow.evaluation` the node of the chosen lift, the
restricted parameters and the measures come directly from the
ordinary realization. `evaluation_value` holds by definition.

## The two projections

`LieProjection` uses a geometric field \(E\) and a map of the separable
closure of the base field into \(E\) extending its specified embedding.
The `ProjectionFamily` over the image of the original argument
includes the integral models and comparisons at reached nodes. Its
initial covering component must be the image of the chosen derived
component. The original and covering evaluations separately present
the two systems of ordinary values at the full root sets. Given
`StableComparison`, `LieProjection.value_eq` applies the transport
lemma on each side and uses the comparison at these root sets.

`ProjectionArgument` implements the common toral equation of §5.3
(p. 151) in the coordinates of `CentralProjection.descentMap`.
The first argument \(m\) evaluates a geometric Lie element with
positive valuation on every character. The intermediate center and
cover components \(z,d\) map to \(m\) in the invariant coordinates,
and the barred argument \(b\) is obtained by restricting \(d\).
The twist representation is faithful and finite. The numerical
hypotheses are \(\operatorname{rank} Y\le N\), \(e>0\) and
\(Ne+1<p\). The application must supply the rank and ramification
bounds. `comparisons` substitutes the two argument formulas, applies
`DescentProjectionStatement` to the given solution and takes the
stable comparison from each of the two conclusions. The result is
conditional on that statement and the geometric data.
