# Proof of the one-block coordinate identities

`Langlands.Endoscopy.CoTempered.oneBlock` proves
[`OneBlockStatement`](OneBlock.md). On a presentation with one GL block, the
operator transported along the evaluation of the GL tensor agrees with the
original operator of `R.op p z c` on the normalized map, on the paired
extension and on the self-map. The proof first establishes these three
identities for an arbitrary transported operator `ParabolicModel.Operator.reindex`
and then specializes them.

## Transported operators

Let $e:M\simeq N$ be an isomorphism of topological groups, $T:\pi\simeq\sigma\circ e$
an equivalence of complex representations, $P$ a parabolic model with Levi $M$
and $A$ an operator for a Weyl lift $w$, with normalized map $J$ and extension $E$.
Write $F$ for `indReindex e σ T P` and $A'$ for `A.reindex e σ T`.

- `ParabolicModel.indReindex_apply`: $(Ff)(g)=T(f(g))$. The map $F$ is smooth
  induction of the twisted equivalence, which postcomposes values, so this holds
  by definition.
- `ParabolicModel.Operator.reindex_normalized_apply`:
  $(A'.\mathrm{normalized}(Ff))(g)=T((Jf)(g))$. By definition the left side is
  the value at $g$ of $F_w(J(F^{-1}(Ff)))$, where $F_w$ again postcomposes by
  $T$. Cancelling $F^{-1}F$ by `Representation.Equiv.symm_apply_apply` gives the
  right side.
- `ParabolicModel.Operator.reindex_extension_apply`:
  $A'.\mathrm{extension}(Tv)=T(Ev)$. The extension of $A'$ is $TET^{-1}$, and
  $T^{-1}T$ cancels in the same way.
- `ParabolicModel.Operator.reindex_selfMap_apply`:
  $A'.\mathrm{selfMap}(Ff)=F(A.\mathrm{selfMap}\,f)$. Both sides are sections of
  the same induced representation, so equality is checked on the underlying
  functions (`Subtype.ext` twice and `funext`). The self-map applies the
  extension to the values of the normalized map, so the value of the left side at
  $g$ is $A'.\mathrm{extension}((A'.\mathrm{normalized}(Ff))(g))$, and that of the
  right side is $T(E((Jf)(g)))$. The normalized and extension identities
  above turn the first into the second.

No property of the parabolic model, of the Weyl lift or of the operator is used
beyond these definitions.

## Specialization

In `oneBlock`, the data $e$, $\sigma$, $T$, $P$ and $A$ are `R.blockLevi p h j`,
`R.blockRep p j c`, `R.blockTensor p h j c`, `R.model p` and `R.op p z c`. With
these, `R.blockOp p h j z c`, `R.blockInd p h j c` and `R.blockTensor p h j c`
are by definition $A'$, $F$ and $T$. The normalized map of `R.op p z c` is
`R.normalized p z.toWeyl c` and its self-map is `R.selfMap p z c`. The three
conjuncts of the statement are therefore the three lemmas on transported
operators. The proof uses neither the hypothesis $p.t=1$ nor the choice of $j$
beyond their role in defining these maps.

## Source

The change of coordinates concerns the normalized self-intertwiner of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, §1.10,
pp. 30–33, and the maximal parabolic of §6.3, pp. 106–108. The identities
proved here compare two coordinate systems of the Library's model of these
operators, as explained in [`OneBlock`](OneBlock.md); the proof uses only the
definitions of that model.
