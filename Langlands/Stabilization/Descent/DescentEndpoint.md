# Row comparison and the corrected sum in VII.5.9

`DescentEndpointStatement` separates the justification of equality on a
pair of test germs from the calculation with that equality. It is a
conditional consequence of the identity comparison, substitution,
rank, component and scalar statements in its hypotheses, together with
`DescentIndividual.germ_sum`. The geometric and analytic realization of
the rows is separate.

## Which comparison applies

* For a quasi-split inner host, III.6.3, p. 383, refers to III.6.1 (1),
  p. 376. `Diagonal` specifies a `SelfComparison` on one pin with identity
  rational cocharacter map, one ordinary system, one chart and equal Haar
  measures. This includes its specialization, local and germ conditions
  and finiteness of the first slices. The identity clause of
  `NonstandardScalarIdentityStatement` and the germ-pair characterization
  in `NonstandardSubstitutionStatement` suffice for equality even if the
  two test representatives differ. The first implication uses no `Below`
  hypothesis. Choosing these common coordinates on the actual covers
  remains an input.
* Otherwise take a nonexceptional pair and a common family `M` with
  `M.Below (DescentRank.limit A.X)`. Put $n=\dim G_{\rm SC}$.
  For a particular host `Range` requires positive dimension and
  `DescentStrict.Geometry` for this pair and triple. The strict
  substitution of III.6.2, p. 382, then applies away from the exceptional
  set. For the other hosts `Range` uses only $N\le n$ from III.6.1,
  p. 377. Here the endpoint is $n+1$, so comparison at cost $n$ must
  already be available, even when $n=0$. This follows the order of
  VI.5.8, pp. 703–704, without extending the strict inequality printed
  on p. 830 to all hosts. A particular host of dimension zero would
  admit no such row. Empty families require no positivity witness.

## The weighted term

`Rows B f M Q` retains the two last inputs of `DescentCorrection.Local`
with the bound replaced by a predicate on the very same row. For the
sum take $Q(r)$ to be `r.second = r.first`. For a triple $t$ in the
fibre $J(H)$ write $m$ for the source chamber stabilizer order.
`adjusted` is $m^{-2}$ times `L.contribution p t f`. The original positive
component power in VII.3.2, p. 789, and the stabilizer in the weight give
two powers in `DescentScalarStatement`. Removing them gives the
normalization of VII.5.8 (4), p. 830. With the row equality the result
is $C(\widetilde G)|W^{\bar H}|$ times the first unipotent evaluation,
as in VII.5.9 (1), p. 831.

`Product.Laws` uses the indices `B.rows h x t` for the transfer factors
and the inverse Tamagawa number for the pullback. Summing over the
finite $J(H)$ gives `B.Y.localSum h` before the target pair weight.
Given the decomposition into partial sums from `DescentTriplesStatement`,
VII.5.9 (2) therefore takes the form
\[
  \operatorname{refined}(p)(f)-\operatorname{excess}(p)(f)
   =\operatorname{weight}(p)^{-1}\sum_h \operatorname{localSum}(h).
\]
The inverse target weight divides by both the target Weyl and stabilizer
orders. The subtraction retains the original auxiliary distribution and
does not presume that the excess vanishes.

## Sources

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* (2016).

* `moeglin-waldspurger-2016-twisted-stabilization-1`, III.6.1–3,
  pp. 375–383, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
* `moeglin-waldspurger-2016-twisted-stabilization-2`, VI.5.8, pp. 703–704,
  VII.3.2–3, pp. 789–790 and VII.5.8 (4)–5.9 (2), pp. 830–833,
  SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
