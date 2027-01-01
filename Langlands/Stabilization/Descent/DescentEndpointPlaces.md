# Enlarging the places of a nonexceptional parameter

`DescentEndpointPlacesStatement` states the passage in MW VII.3.5–6,
pp. 792–794, from the comparison on good nonexceptional parameters to
the geometric input `DescentSpectral.Host.Premises.descent`. It uses the
splitting argument of VII.2.3–5, pp. 780–787, in particular VII.2.5 (i).
The levels belong to a single `Host` $C$ in the notation of
`DescentSimultaneous.Steps.host`. A level is indexed by the finite places
$V$ containing `C.ram`. Its system also includes the infinite places.

`Levels C` chooses outside-place data at every level. `GoodComparison`
requires the endoscopic and invariant coefficients to agree at the
chosen occurrence of each level when the parameter is good for these
data and outside the exceptional set. For a non-inner host this is the
input to be supplied by the triangular comparison. On an inner host the
`away` implication of `DescentResidual.Reduction` is vacuous.

For a non-inner host, `Enlargement` concerns a nonexceptional parameter
$x$ failing goodness at $V$. It requires a finite $W$ containing $V$ and
common global coordinates, with $x$ good at $W$ after transport. The
identity `C.host` at both levels identifies their triplets with `C.X`.
Particularity is consequently the same. Membership in `centralClasses`
is transported along equality of coordinates. Thus the larger parameter
is still nonexceptional.

`Splitting` requires the ordinary and endoscopic formulas at $V$ for
this enlargement. They use the same finite indexing, weights, forms on
the omitted places and induction maps at the retained places, with top
weight one and no additive residual. `Tensors` specifies a single linear
map taking the two actual distributions at $W$ to their respective
tensors, so equality of the distributions implies equality of the
tensors. At the top this map uses $C$ and the transported parameter.
Each proper index uses a member of the same host family over the same
field, with strictly smaller simply connected dimension, at $W$.
The formulas and these decompositions are hypotheses. The statement
does not construct Levi models or prove existence of the enlargement.

The proper comparisons follow from `H.Prior C.X` by the strict branch
of `Earlier`, since $C$ is non-inner. The top comparison follows from
`GoodComparison` at $W$. Applying `SplittingDiscrepancy` with zero
residual gives equality at $V$. In particular the comparison at a bad
parameter does not use its vanishing. Combining this result with the
centre and localization hypotheses in `Localization` gives `Reduction`
at every level. `DescentResidualStatement` then gives `C.FiniteResidual`
and `C.Reduced`. Comparison on the exceptional classes themselves is
left to the spectral argument.
