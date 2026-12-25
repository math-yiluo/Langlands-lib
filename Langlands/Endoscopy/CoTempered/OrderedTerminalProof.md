# Detecting the terminal degree on the identity component

The theorem `Langlands.Endoscopy.CoTempered.orderedTerminal` proves
`Langlands.Endoscopy.CoTempered.OrderedTerminalStatement`. The statement has two
conjuncts, proved in turn.

## Equal degrees from isomorphic restrictions

Let `C` be terminal data on the identity component and let `π`, `ρ` satisfy
`LabelTerms C M π m Z μ` and `LabelTerms C M ρ n Z μ`, with an isomorphism between
the restrictions of their models to the identity component.

- Lemma `above`. The `ExactTerminal` datum in `LabelTerms` for `ρ` at degree $n$
  makes every term `Complex.Term` of cardinality greater than $n$ a subsingleton.
  If $n<m$, the homogeneous carrier `Complex.Degree` in degree $m$ is therefore a
  subsingleton, and so is the connected terminal object `(C.connected m).obj` of
  the restriction, being the image of the surjective terminal projection
  `Complex.terminalProjection_surjective`.
- Lemma `le`. At degree $m$, `ComponentEuler.assigned_label` makes the full
  terminal representation `C.fullObj m (L.model π)` an irreducible summand. Its
  underlying vector space, which is that of the connected terminal object of the
  restriction of `π`, is nonzero. The functor `C.connected m` carries the given
  isomorphism of restrictions to an isomorphism of connected terminal objects, so
  $n<m$ would make a nontrivial space a subsingleton. Hence $m\le n$.
- Lemma `pair`. Applying `le` with the labels interchanged gives $m=n$. At this
  common degree, `assigned_label` applied to both labels gives the two summands of
  `TerminalDeterminant.Pair`, with the correction `Z.correction D` from the split
  center ranks, which is trivial on the identity component by `Z.trivial_on D`.

## Determinant partners on the old row

Let `X` be a swap at the key `x` of a packet table with regular Haar measure, let
the old row carry the data of `OrderedTerminal.Terms`, and let `d` be a
determinant twist of the original group with
`(B.packet X.original).label c = d.twist ((B.packet X.original).label b)`.

- Lemma `along` transports this equation along the equality of group indices
  obtained from `B.group_eq` and `B.unique`, so that
  `X.old.label c = (SwapDeterminant.transported X d).twist (X.old.label b)`.
- Lemma `restricted`. `Tempered.residualSpectrum` supplies the linear independence
  of the characters of the full spectrum (`B.Independent x`), the component tests
  `B.S.ComponentTests`, and, for the quotient character `D.character` (equal to $1$
  on the identity component and $-1$ off it), a determinant twist `t` with an
  equivalence between the model of `t.twist π` and the model of `π` twisted by that
  character. By `ComponentTests.split`, the character of every class on a test
  function is the sum of its characters on two tests supported on the components
  of parity $0$ and $1$. On a test supported on the component of parity $e$, the
  field `DetTwist.trace` multiplies the character of a class by
  `parityCharacter e` under either twist `d` or `t`. Hence `d.twist π` and
  `t.twist π` have the same character on every test function, and linear
  independence gives `d.twist π = t.twist π`. As the quotient character is trivial
  on the identity component, the equivalence intertwines the restrictions, giving
  an isomorphism between the restrictions of `π` and of `d.twist π`.

The data of `OrderedTerminal.Terms` give degrees `m` and `n` with `LabelTerms` for
the labels of `b` and `c` with the same `C`, `Z` and `μ`; the lemma `pair`, fed
with the isomorphism from `restricted`, gives the required
`TerminalDeterminant.Pair`.
