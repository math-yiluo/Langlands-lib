# Proof of the change of auxiliary data in the global discrete comparison

`heckeAuxiliary` proves [HeckeAuxiliaryStatement](HeckeAuxiliary.md). That
statement formulates the comparison of transfers through two auxiliary data in
Arthur, *The Endoscopic Classification of Representations*, §3.2, p. 134, for
connected Hecke presentations of the ordinary discrete recursion. The proof assumes the four hypotheses of the statement: the
Hecke level, proper, component and twist statements. The level statement
supplies a finite level containing a given test. The proper statement supplies
the evaluation of transferred terms on matching tests. The component statement
is passed twice to the twist statement, and the twist statement gives the
invariant form under a spectral transport. No other input is used. The two
quasisplit hypotheses on the original sites in the last assertion are not
needed: only the common group of the refinement has to be quasisplit.

## Rows

Let `R : HeckeRows M M' p T`.

- `HeckeRows.matches_pull`: if `M.Matches f g`, that is, the orbital
  evaluation `M.orbital f` equals the stable evaluation `Y.stable g`, then
  at a row $r$ of the new group the `source` and `target` fields give
  $M'.\mathrm{orbital}(p f)(r) = w(r)\, M.\mathrm{orbital}(f)(\mathrm{row}\, r)$
  and $Y'.\mathrm{stable}(T.\mathrm{pull}\, g)(r) = w(r)\, Y.\mathrm{stable}(g)(\mathrm{row}\, r)$.
  These are equal, so `M'.Matches (p f) (T.pull g)` holds by function
  extensionality.
- `HeckeRows.orbital_ne`: write $x = M.\mathrm{orbital}(f)(\mathrm{row}\, r)$
  and $w = w(r)$. By `source` the new value is $w x$. If $w x = x$ then
  $(w - 1)x = 0$, and $x \neq 0$ forces $w = 1$ as a complex number, hence as
  a unit (`Units.val_eq_one`). This contradicts $w \ne 1$.

These two lemmas give the first conjunct of the statement.

## Matching tests on proper descendants

`HeckeDiagram.exists_matches` shows that under `D.Inputs` every test $f$ on
the stage `D.X i` is matched on each proper class $c$ by some test on
`D.X (A.next i c)`.

- Membership of $f$ in the Hecke space includes a Hecke bound $b$ of $f$. The
  second conjunct of `HeckeLevelsStatement`, applied to the compatible levels
  of the stage, gives a finite set $S \supseteq V$ such that every test with
  bound $b$ lies at level $S$. So $f$ is the inclusion of a test $f_S$ at
  level $S$, and `includeLevel f_S = f` holds by definition.
- If $c$ is in `D.active i S`, the `level` field of `(D.proper i).Admissible`
  gives `AtLevel S`, and its `transfer` field applied to $b$ gives a test $g$
  at level $S$ with `Matches (includeLevel f_S) (includeLevel g)`.
- Otherwise the `inactive` field gives `orbital f = 0`. The stable evaluation
  is linear, so it is also $0$ on the zero test, and $0$ matches $f$.

## Transport along a change

`HeckeDiagram.transport` proves `Transport D E t i j T` from
`Change D E t i j T` for $t \geq 0$, under `D.Inputs` and `E.Inputs`, by
induction on `Change`. In the `step` case the induction hypothesis gives
`Transport` for every pair of children `A.next i c`, `B.next j (classes c)`
with the lower twist `low c`.

- `invariant`: `HeckeTwistStatement`, with `HeckeComponentStatement` as both
  of its hypotheses, applied to the spectral transport `spectral` gives
  `Agrees`. Its `invariant` field is the required identity.
- `proper`: fix $f$ and put $f' = $ `T.pull f`. For each proper class $c$ of
  `A.site i`, choose $g$ matching $f$ on $c$ by `exists_matches`. By
  `HeckeRows.matches_pull` for `rows c`, the pullback `(low c).pull g`
  matches $f'$ on `classes c`. The `transfer` field of `ProperAt` from
  `HeckeProperStatement`, on both diagrams, evaluates the two transferred
  terms as the residual forms of the children on $g$ and on
  `(low c).pull g`. The `residual` field of the induction hypothesis
  identifies them. With `coeff c` this gives
  $\iota_B(\mathrm{classes}\, c)\cdot \mathrm{transferred}_B(\mathrm{classes}\, c)(f')
  = \iota_A(c)\cdot \mathrm{transferred}_A(c)(f)$, on the components
  extended from $f'$ and $f$.
  `Diagram.proper_hasSum` on `B`, reindexed along the bijection `classes`
  (`Equiv.hasSum_iff`), is then a sum over the classes of `A.site i` of the
  same terms as `Diagram.proper_hasSum` on `A`. `HasSum.unique` identifies
  the two sums.
- `residual`: the residual form of a Hecke diagram is the recursive residual
  of the site on the extended test. `Diagram.residual_eq` writes it as the
  ordinary trace minus the proper sum. The ordinary trace on the extended
  test is the invariant form of the component by definition, so the two
  previous items give the identity.

## Refinement

`HeckeDiagram.residual_eq_of_refinement` takes a refinement `R` over a
diagram `L` with `L.Inputs`, a radius $t \ge 0$, and tests $g$, $h$
matching the same source test $f$ through `M` and `N`.

- `transport` applied to `R.changeLeft t` and to `R.changeRight t` gives
  $D.\mathrm{residual}_i(g) = L.\mathrm{residual}_k(\mathrm{left.pull}\, g)$
  and $E.\mathrm{residual}_j(h) = L.\mathrm{residual}_k(\mathrm{right.pull}\, h)$.
- `HeckeRows.matches_pull` for `R.first` and `R.second`, with the identity on
  the source, shows that both pullbacks match $f$ through `R.common`. So
  their stable evaluations on `L.X R.k` agree.
- The site of `R.k` is quasisplit by `R.quasi`, so the `stable` field of
  `L.Inputs` says that the residual form of `L` at `R.k` factors through the
  stable evaluations. The two values in the first item are therefore equal.

`heckeAuxiliary` assembles the statement from these results. The two row
lemmas give the assertion on `HeckeRows`. For two diagrams with their inputs,
`transport` gives the assertion on `Change` and `residual_eq_of_refinement`
the assertion on `Refinement`.
