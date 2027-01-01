# The projected valuation on stable fibres

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 28–30, uses almost compact support in the auxiliary stable term of
Proposition 3.1(b′), equation (3.2′). The construction below supplies a
height for cutting that term into pieces. It is a derived construction for
the local parameter spaces of `StableFibres`.

Let \(Y\) be a stable space over a nonarchimedean local field. Write \(H\)
for its downstairs group and \(D\) for the valuation height of \(H\).
If a locally constant function \(v\) on the given parameter space satisfies
\(D(x)=v(Q(x))\), `ofValuation` pulls the chart back along the auxiliary
projection. `comparison_ofValuation` applies `valuation_comparison` from
`LocalAuxiliaryValuation` to compare this chart with the full auxiliary
valuation. The comparison allows finitely many full heights modulo kernel
translations on each projected fibre. For a `FullCentre` with closed
downstairs subgroup, `FullCentre.compactFibres_valuation` also gives
compact full height fibres on the inverse image of that subgroup.

## Constancy on the original fibres

Assume now that the field has characteristic zero, the automorphism of
\(H\) is the identity, and \(P\) supplies stable fibres. For geometrically
conjugate points `valuation_geometric` transports `Twisted.twistedStableHeight`
through `ordinaryLogEquiv_height`. To pass to all points of a fibre, let
\(s\) be semisimple and \(v\) a commuting unipotent element. In every
rational matrix representation, \(A^n-1\) is \(A-1\) times a commuting
geometric sum, so all \(v^n\) are unipotent. The finite orbit cover in
`P.reps` now puts the heights of \(v^n s\) in a finite set. These heights
form an arithmetic progression in a torsion-free lattice. A nonzero step
would give an injection from the natural numbers into that set.
Thus `valuation_jordan` gives \(D(vs)=D(s)\). Jordan decomposition,
constancy of \(Q\) on the same products and the classification of
semisimple points in `P.classes` prove `valuation_of_parameter_eq`.

## An attained parameter space

`valuedFibres` uses the image of \(x\mapsto(Q(x),D(x))\), with the
valuation lattice discrete. Clopen rectangles give a clopen basis in the
product, and the image has the subspace topology. The pair is continuous,
and stability follows from stability of \(Q\), projection of geometric
conjugacy and invariance of the valuation. `valuedFibres_eq_iff` shows
that equality of the first coordinates suffices for equality of pairs.
Consequently the semisimple sets admit the original representatives and
`valuedFibres_over` identifies the associated spaces of stable distributions.

`valuationHeight` uses the second coordinate as its locally constant height.
The first projection is continuous, so `valuationHeight_near` refines the
original neighbourhood filter on regular indices. This gives an inclusion
of vanishing subspaces and a surjection of local test quotients. Hence
`valuationHeight_finite` preserves finite dimensionality when it holds for
the original parameters.

`valuationTransfer` composes a supplied transfer norm with the first
projection. Every parameter is attained, so `valuationTransfer_height_iff`
reduces compatibility of the projected height with that norm to equality
on rational points of \(H\). The equality on rational points still needs
to be established for the norm in question.
