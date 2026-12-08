# The cocycle on restricted discrete series presentations

`RestrictedCocycleAt` is the cleared cocycle on parameter restrictions for
fixed inducing blocks and a fixed pair of permutations. The restriction
witness for each presentation guarantees that its ambient denominator is
nonzero on a dense set along the parameter map. Their common regular locus
is dense and open, and the ambient cocycle gives the cleared composition
identity there. Each compact evaluation of the identity is continuous in
the parameter, using admissibility of the middle induction to compose
the chart numerators. The identity therefore holds on the whole
parameter space. At a parameter where the three restricted denominators
are nonzero it also gives equality of the operator values.

`DiscreteSeriesRestrictedCocycleFor` applies this result to inductions of
irreducible admissible discrete series blocks. The complex discrete series
cocycle proved in `ComplexAdjacentInverse` gives
`ComplexDiscreteSeriesRestrictedCocycleStatement`. This is the restriction
of the composition identity in Mœglin–Waldspurger, §I.1(1), printed p. 607.
[Le spectre résiduel de GL(n)](https://www.numdam.org/articles/10.24033/asens.1595/)
