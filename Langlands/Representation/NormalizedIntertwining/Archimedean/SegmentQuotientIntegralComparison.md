# The convergent intertwining integral for segment quotients

Mœglin–Waldspurger (1989), §I.10, printed p. 639, identifies the normalized
operator on a product of segment quotients with the restriction of the
normalized operator that permutes the corresponding lists of discrete-series
factors. The comparison uses the image description of the segment reversal
from §I.8, printed p. 633. The proposition here isolates the comparison of the
unnormalized integrals on their convergence chamber.

`SegmentQuotientIntegralComparisonFor` uses the coarse permutation `τ` of
the quotient blocks and its refinement `σ` moving each segment as a whole.
The map `reversedQuotientSegmentParameter` adds to the outer parameter of each
segment its fine shifts after reversal. The embeddings `E₁` and `E₂` are
injective `(𝔤, K)`-maps from the coarse source and target to the fine source
and target. Each is given by a fixed linear map on compact charts. Wherever
the normalized segment reversal has a value, its range is the range of
`E₁`. On a sufficiently far coarse chamber, any value `A'` of the
convergent fine integral fits in the square `E₂ ∘ A = A' ∘ E₁`, with `A`
given by the convergent coarse integral using the same measure on the field.

`SegmentQuotientIntegralComparisonStatement` takes the conjunction for
`realParameterSystem` and `complexParameterSystem`. The comparison here
concerns only convergent unnormalized integrals. The scalar normalizing
factors and the continuation to a parameter outside this chamber are
handled by separate identities.
