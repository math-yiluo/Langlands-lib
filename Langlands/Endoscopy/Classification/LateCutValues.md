# Stable inputs on an ordered product of lower blocks

`LateCutValuesStatement` supplies `Late.ProperValue` in the coordinates of
`LateBlockOrbits`. This is the proper product part of the restricted comparison
at Arthur, *The Endoscopic Classification of Representations*, (7.4.7), and
Mok, *Endoscopic classification of representations of quasi-split unitary groups*,
arXiv:1206.0882v5, (8.4.1)–(8.4.2). The product calculation combines the
coefficients of Arthur §4.4 and Mok §5.6, as expressed in
[LateCutFactors](LateCutFactors.md), with the fibre of the transferred class
expansion in [LateLowerLifts](LateLowerLifts.md).

Fix global blocks $s$ embedded by $j$, with total degree $N$, a kind $k$, pair
factors $T$ and a Hecke parameter system $P$ with separation and injective
class map. At the label of $\psi=j(s)$ use `ClassProduct` on the datum $e$
with the composite transfer to the ambient class space, and a test $f$
symmetric for the specified symmetries. Give the lifts $p$ of this product
a cut $t_p$ in `blockCuts s k` and a complex value $v_p$.

* `LowerBlocks` for a lower label has finitely many lifts. Each has global
  blocks of the lower degree, mapped by the given lower embedding to the
  specified radius and class **before** the embedding twist. Each also has
  pair factors satisfying `Signs` and a linear transfer value on symmetric
  tests. `terms` uses the order of its component group and the epsilon
  character at its Arthur element.
* `Stable` requires the lower formula on symmetric tests at one representative
  of an occupied label. This formula sums over all its lifts. For an empty
  lift set the stable form at the label must vanish on symmetric tests.
* `CutLifts` assigns each product lift a fitting pair of labels. Over each
  fitting pair it identifies the fibre with the product of the two lower
  lift sets, with `Stable` for kind $k$ on the left and `minusKind k` on
  the right. After the respective twists the two `CutSide` conditions mark
  embedded matches by zero and one and compare the off-diagonal root numbers
  within each part. The value $v_p$ must be the tensor pairing of the lower
  transfers on the tensor test from $f$.

The resulting `ProperValue` has order `cutOrder` of $t_p$, sign the parity
character of `splitParity` for $T$ at $t_p$, and value $v_p$. No coefficient
factorization is required in `CutLifts`. Existence of the class expansion,
the lower stable formulas, the identifications of lifts and the transfer
and root comparisons remain hypotheses. This step uses no local character
identity at the distinguished place.
