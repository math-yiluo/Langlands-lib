# Proof of the stable coefficient recursion under induction

`sigmaInduction` proves `SigmaInductionStatement`, the tensor form of the
lemma of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.3.11, printed p. 299:

$$
  \sigma^G_J(\delta^M) = \sum_{L,\ J\in\mathcal J^L_R} e_R^G(M,L)\,
     \sigma^L_J(\delta)^M .
$$

MW prove it by the argument of II.1.14(ii), printed pp. 234–239, applied to
the ordinary induction formula of II.3.10, printed pp. 296–299. The Lean
proof follows that route. It subtracts the nonidentity terms from ordinary
induction, which is the second component of `rowInduction`, the proof of
`RowInductionStatement`.

## Normalization

The weights are those of `endoscopicFactor`: an elliptic parameter with
center index $i$ has weight $m/i$, a nonelliptic one has weight $0$. Here
$m=1$, as in the normalization of II.3.5 (1) with Levi center index one
used in `rhoIdentityJ`. `SigmaDiagram` requires `m = 1` and `r = 1`, and
`StableRow.index` gives the identity parameter `none` index one, so the
identity has weight one. The coefficient of the result is
`DescentDiagram.e` at the identity. This is `descentE`, which is
$d_R^G(M,L)$ divided by the index of the fixed ambient dual center in the
intersection of the fixed Levi centers when $\mathcal A_M^G$ and
$\mathcal A_L^G$ are complementary in $\mathcal A_R^G$, and $0$ otherwise.
The ordinary formula carries $d_R^G(M,L)$ (`descentD`). All characters and
lattices are in numerator coordinates for one positive denominator $N$.
Equality holds in the tensor product of the full ambient germ space with
the upper induction quotient, after `includeGerm`.

## The argument

1. `StableRow.sum_entry`. The entries of a row are indexed by
   `Option Y.U`, with `StableRow.sigma` at `none` and the projected smaller
   coefficients at `some i`. Summing them with the weights above gives
   `rhoIdentityJ`. By `rhoIdentityJ_eq` this is `StableRow.rho`, which is
   `StableRow.ordinary` on the underlying geometric input
   `forgetStable q t δ`.
2. `SigmaDiagram.upper_entry` applies step 1 to the upper row after
   `includeGerm`. The fields `identity` and `matchesTop` of `SigmaDiagram`
   identify the diagram's weights with those of the row.
3. `SigmaDiagram.lower_entry` applies step 1 in each lower row after
   summing over the classes `D.above l J` and applying
   `OrbitRows.transport`. Linearity of `transport` and an interchange of
   the two finite sums give the transported ordinary rows. The fields
   `identity` (with `r = 1`) and `matchesLower` identify the weights.
4. In `sigmaInduction`, let `upper` be the included entries of the upper
   row. The hypothesis on the nonidentity elliptic parameters says that
   `upper (some i)` equals `DescentDiagram.terms lower (some i)`. The
   identity is elliptic with index one, and it projects to the elliptic
   identity of every lower row. So `DescentDiagram.identity_term` reduces
   the claim at `none` to the equality of the two full weighted sums.
5. `DescentDiagram.sum_terms` rewrites the weighted sum of the descent
   terms as $\sum_l d_R^G(M,L_l)$ times the weighted lower sums. By step 2
   and the hypothesis on `forgetStable q t δ'`, the left side becomes the
   included ordinary row of the induced input. The second component of
   `rowInduction`, applied to the given restrictions `R` and to
   `forgetStable p s δ`, rewrites it as a sum over the Levi spaces. The
   field `spaces` matches the split spaces, and step 3 matches each Levi
   term.

The identity parameter projects to `none` in every lower row (the field
`identity`). So the right side of `identity_term` is the sum over the Levi
spaces of $e$ times the lower `StableRow.sigma` terms, transported. This is
the asserted formula.
