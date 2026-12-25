# Proof of the two applications of Proposition 8.1 in Proposition 10.3

The module `Langlands.Stabilization.Geometric.LeviLevelTransferProof` proves
`LeviLevelTransferStatement` of the module
`Langlands.Stabilization.Geometric.LeviLevelTransfer` as the theorem
`leviLevelTransfer`. The statement expresses the two uses of Proposition 8.1
in the proof of Proposition 10.3 of J. Arthur, *A stable trace formula I.
General expansions*, Doc. Math. 7 (2002), pp. 139–140: the splitting of the
extension sum in the expansion of (10.12), and the enlargement of the sum over
$M'$ in (10.13) from $\mathcal E_{\mathrm{ell}}(M,V)$ to
$\mathcal E_{\mathrm{ell}}(M,S)$.

Proposition 8.1 enters through the theorem `unramifiedLeviTransfer` of the
module `Langlands.Stabilization.Geometric.UnramifiedLeviTransferProof`, which
proves `UnramifiedLeviTransferStatement`. Two of its five parts are used:
part 4, the identity (8.2)
$r^G_M(\ell) = \sum_{G'} \iota_M(G,G')\, s^{\widetilde G'}_{\widetilde M'}(\ell')$
(`X.transferred p (X.image p m l) = X.endoscopicExpression p m l`) for a datum
with a local model (`X.LocalModel`), and part 5, the vanishing of the
endoscopic expression for a datum that ramifies at a place of $S \setminus V$
(`X.DatumRamified`).

## The extension calculation for (10.12)

Fix the correspondence `C`, a Levi subgroup $R$ of the quasi-split form, a
datum $R'$ and a record `P : C.LevelProducts X R d` of the product
factorizations. The private theorem `LevelProducts.local_eq` proves, for each
index `i`,

`D.B R d i = C.I R d i - if G.toMultipleGroup.IsQuasiSplit then C.S R d i else 0`,

which is the identity `LocalFormula` at `(R, d, i)`. It is Arthur's
decomposition of $B_{R'}(\dot\gamma'_S, f)$ as the sum over all of
$\mathcal E_{R'}(G)$ minus $\varepsilon(G) s^G_R$, with the full sum
identified with $r^G_R(\ell) f^{R'}(\delta')$ by Proposition 8.1.

Write $c$ for `P.factor i`. Define a function `f` on the extensions
`X.Ext P.pair P.datum`: when `P.product i = some l`, the value at `e` is
`X.coeff P.pair P.datum e` times the stable value
`X.stableFunction (X.target P.pair P.datum e) (X.transport P.pair P.datum e l)`
times $c$; when `P.product i = none`, it is zero. The proof computes three
sums of `f`.

1. The sum over all extensions is `C.I R d i`. By `P.ordinary`, `C.I R d i`
   is `X.transferred P.pair (X.image P.pair P.datum l)` times $c$ when the
   index has the product `l`, and zero otherwise. In the first case part 4 of
   `unramifiedLeviTransfer`, applied with the local model `P.model`, rewrites
   the transferred value as `X.endoscopicExpression`, the sum over all
   extensions of coefficient times stable value; distributing $c$ over this
   finite sum gives the sum of `f`. In the second case both sides are zero.
2. The sum over the proper extensions, the labels `P.full (.inl t)`, is
   `D.B R d i`. The definition `LeviExtensionSum.B` is the finite sum over `t`
   of `D.extensionWeight R d t * D.value R d t i`, and `P.weight` and
   `P.proper` identify each term with `f (P.full (.inl t))`.
3. The sum over the additional labels `P.full (.inr q)`, where `q` ranges over
   the proofs that `G` is quasi-split and the datum is distinguished, is
   `if G.toMultipleGroup.IsQuasiSplit then C.S R d i else 0`. If both
   conditions hold there is exactly one such label; its coefficient is one by
   `P.unit` and its term is `C.S R d i` by `P.self`. Otherwise there is no such
   label and the sum is zero; if `G` is quasi-split, the datum is then not
   distinguished and `P.other` gives `C.S R d i = 0`.

Since `P.full` is a bijection from the disjoint union of the proper extensions
and the additional labels onto all extensions, the sum over all extensions is
the sum of the second and third sums (`Equiv.sum_comp` and
`Fintype.sum_sum_type`). Hence `D.B R d i` is `C.I R d i` minus the third sum.

## Levis that do not come from the group

For the identity `VanishingInput`, let $R$ be a Levi subgroup with
`¬ Vanishing.ComesFrom C.twist (C.map R)`, that is, `R ∉ C.matching`. By
`P.ordinary` the value `C.I R d i` is zero or a product with the factor $c$,
and `P.missing` gives $c = 0$. So `C.I R d i = 0`. This is Arthur's remark
on p. 140 that the first term vanishes if $R$ does not come from $G$, by the
definition of $f^{R'}(\delta')$.

## The excluded ramified data of (10.13)

The second conjunct turns `LeviLevelData` into `LeviLevelInputs`. Every field
of `LeviLevelInputs` other than `outside` is a field of `LeviLevelData` with
the same statement and is copied. For `outside`, let `x` be a proper pair with
`¬ U x.1` whose image is a product `Y.I.productE d l`. The field `ramified`
(`RamifiedImages`) gives a pair `p`, a datum `m` with `X.DatumRamified p m`, a
local model of `m`, and a class `l'` with
`Y.I.leviTransferred rM l = X.transferred p (X.image p m l')`. Part 4 of
`unramifiedLeviTransfer` with this local model rewrites the right side as
`X.endoscopicExpression p m l'`, and part 5 shows that it is zero. This is
Arthur's observation that the factor $r^G_M(\ell)$ vanishes when $M'$ lies in
the complement of $\mathcal E_{\mathrm{ell}}(M,V)$ in
$\mathcal E_{\mathrm{ell}}(M,S)$, so that the sum over $M'$ in (10.13) may be
taken over $\mathcal E_{\mathrm{ell}}(M,S)$.
