# The Whittaker–Schwartz bound for every actual cuspidal realization

`Langlands.Global.RankinSelbergGlobal.equalWhittakerSchwartz` proves the
unchanged proposition `EqualWhittakerSchwartzStatement.{u}` of the module
`Langlands.Global.RankinSelberg.EqualGaugeReduction`, with no hypotheses.

The statement retains every number field `F : Type u` with compact
`AdeleQuotient F`, every natural number `r`, including `r = 0`, and every
`Automorphic.CuspidalOperatorRealization F r` of rank `n = r + 1`. For each
such realization `T`, `EqualWhittakerSchwartzBound F T` gives one nonnegative
real threshold `C`. It is chosen before the standard additive character `ψ`,
the vector `v` of `T`, the Schwartz–Bruhat function `Φ` on row vectors and the
real exponent `σ > C`. The conclusion is finiteness of the lower integral

`∫ ‖W(g)‖ ‖Φ(e_n g)‖ |det g|^σ dg`

over `N_n(𝔸) \ GL_n(𝔸)` with respect to `whittakerQuotientMeasure F n`. Here
`W` is `cuspWhittaker F T ψ v`, `e_n g` is `lastRow F r g`, and `|det g|` is
`detNorm F n g`, all evaluated at the chosen representative `p.out` of the
quotient point `p`.

## Proof

The proof is the single term
`equalGaugeSpecialization whittakerSchwartzGauge`, formed at the universe `u`
of the statement.

- `equalGaugeSpecialization` (module
  `Langlands.Global.RankinSelberg.EqualGaugeSpecialization`) proves
  `EqualGaugeSpecializationStatement.{u}`. This is the implication
  `WhittakerSchwartzGaugeStatement.{u} → EqualWhittakerSchwartzStatement.{u}`.
  Its proof takes the cusp-function space `cuspSpace F T`, with derivative
  family `cuspDerivative F T`. The theorem `whittakerDecayClass_cuspSpace`
  shows that this space is a Whittaker decay class.
  `CuspCentralBound.exists_norm_cuspFunction_le` supplies one central power
  exponent for all of its functions. The resulting space bound is transported
  to vectors of `T` along `cuspEquiv F T`, which leaves the threshold
  unchanged.
- `whittakerSchwartzGauge` (module
  `Langlands.Global.RankinSelberg.WhittakerSchwartzGauge`) proves
  `WhittakerSchwartzGaugeStatement.{u}` with no hypotheses. Its proof combines
  the pointwise simple-root majorization `whittakerSimpleRootMajorization`
  with Mellin convergence of the Schwartz–Bruhat torus majorant.

Applying the first theorem to the second gives the target. The theorem adds
no assumption and no `sorry`. Apart from the standard axioms `propext`,
`Classical.choice` and `Quot.sound`, it uses only these two Library theorems
and the results they import.

## Provenance

The weighted integral is the Whittaker–Schwartz integral in the equal-rank
unfolding of Jacquet–Shalika, *On Euler Products and the Classification of
Automorphic Representations I* (1981), §4.5, printed pp. 550–551. The Markdown
page of `EqualGaugeReduction` explains this correspondence. This module is an
internal composition of the two imported Library theorems. Their Markdown pages
describe the analytic arguments. This assembly attributes no further
statement to the literature.
