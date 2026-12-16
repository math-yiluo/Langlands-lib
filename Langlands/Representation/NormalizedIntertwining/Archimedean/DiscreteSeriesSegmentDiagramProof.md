# The archimedean segment diagram for discrete series

`discreteSeriesSegmentDiagram` proves `DiscreteSeriesSegmentDiagramStatement`
from `GenericSegmentInputs`. It gives the diagram of Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)* (1989), §I.8, Lemma (i)–(ii), pp. 633–638,
for discrete series blocks over both `ℝ` and `ℂ`.

The proof applies `discreteSeriesSegmentDiagramReduction` to five theorems.
The reduction uses the real and complex components of each theorem separately.
Write `A₁, …, A₅` for the restricted operators in the order of the statement
and `N_σ` for the operator on the induced segment quotients.

* `discreteSeriesSegmentRealization` gives the injections `E(t)` from one
  map of compact charts. For every `t`, `A₂` is holomorphic there and each
  value has image equal to the range of `E(t)`.
* `restrictedCocycle` gives the two triangles `A₃ = A₂ ∘ A₁` and
  `A₅ = A₄ ∘ A₁` at regular values. `discreteSeriesSegmentQuotientFactorization`
  gives the square, namely `N_σ(t) h = A₄(t) f` whenever `E(t) h = A₂(t) f`
  at such values.
* Under condition (a), `discreteSeriesHolomorphy` gives regular presentations
  with nonzero values at `λ′(s)`. Restriction along the affine map `λ′`
  gives holomorphy of `A₁, A₃, A₅` at `s` and a nonzero value of `A₅`.
* Under (a)–(c), `discreteSeriesSegmentDiagramAtPoint` gives holomorphy of
  `A₄` and `N_σ` at `s` and identifies the images of `A₃(s)` and `A₂(s)`.
  The latter image is the range of `E(s)`.

Finally, if a value of `N_σ(s)` were zero, the range equality for `A₂(s)`
would let us write every `A₂(s) f` as `E(s) h`. The square would then force
`A₄(s) f = 0` for every `f`. The second triangle would make the chosen
nonzero value of `A₅(s)` zero, a contradiction.
