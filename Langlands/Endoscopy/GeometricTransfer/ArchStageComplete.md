# Completeness of fixed support stages on Lie groups

For a finite-dimensional real Lie group $G$ modelled on a vector space,
consider the fixed support topology of Mœglin–Waldspurger, vol. 1, I.5.2,
pp. 120–121. Let $p:G\to B$ be continuous with $B$ Hausdorff, and fix
$K\subseteq B$ compact. `Space.ClosedOnStage` asks that a smooth function
supported in $p^{-1}(K)$ belong to the test subspace whenever it belongs
to its pointwise closure. For locally compact $G$, `Space.stage_complete`
deduces completeness for the uniformity of all word derivatives on compact
sets. This criterion and proof are derived here.

In the product of compact-open function spaces, consider a point in the
closure of the image of `Space.coordinates`. The neighborhood filter
pulled back to the stage is nontrivial. Along this filter, all derivative
words converge locally uniformly. Composing each coordinate with inversion
changes the left regular derivatives into the invariant derivatives of
`SmoothGroupUniformLimit`. Its limit theorem gives smoothness and the
relations indexed by prepending one Lie algebra element to a word.
Inverting again proves `Space.smooth_limit`.

Pointwise convergence gives vanishing of the empty-word limit off the
closed set $p^{-1}(K)$. The criterion makes it a test there, and induction
on words recovers every other coordinate. This proves `isClosed_coordinates`.
The compact-open uniformity respects addition by the embedding in the space
of all functions with uniform convergence on compact sets. Thus the inducing
linear coordinate map is uniformly inducing, and the closed image in the
complete product proves completeness.

For ordinary tests on Hausdorff $G$, the support condition already gives
compact support (`source_complete`). For auxiliary tests the central
character identity at each pair of points is a closed constraint on point
values (`auxiliary_complete`). This case only needs compact support
downstairs.
