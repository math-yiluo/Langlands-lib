# Transport of the one-summand test along restriction

The theorem `starBoundedDistinguished` proves
`StarBoundedDistinguishedStatement` of [the statement page](StarBoundedDistinguished.md),
with the same universe parameters `u v w i g r o a` and the same hypotheses.
The restriction by standard degree is a bookkeeping step in the induction of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7. The
proof uses only lemmas about the restricted assignment proved in
[`StarBoundedProof`](StarBoundedProof.md) and
[`StarBoundedInputsProof`](StarBoundedInputsProof.md), and definitional
unfolding of [`StarBounded`](StarBounded.md).

Fix a local system `L`, a bound `N`, an extension `K` and a key `x` with
`x.G.degree ≤ N` (the hypothesis `hx`). Write `B = L.table K`,
`D = L.transfer K` and `R = L.ops K`. The cut assignment
`StarBounded.cut N L` has the table `StarBounded.table B N`, the transfer data
`StarBounded.transfer N D` and the operators `StarBounded.operators N D R`.
The two conjuncts are proved separately; neither uses the other.

## ECR2 on the restricted assignment

`D.ECR2 x` asks, for every component representative `s`, every test `f`
satisfying the support condition at `s` and every pair `k` of factor tests
matching `f`, that the endoscopic value of `k` equals the packet distribution
of `f` at `s`. The restricted transfer data keep every factor key, factor
parameter, embedding and matching relation of `D`, and the table keeps its
spectrum and parameters. So the support and matching hypotheses for the
restricted data are those for `D`, and the original identity applies to the
same `f` and `k`. The restricted identity is the chain of three equalities:

1. `StarBounded.endoscopic D hx s k`: the endoscopic value for
   `StarBounded.transfer N D` equals that for `D`. The two ordered factor keys
   chosen at `x` and `s` have degrees adding up to `x.G.degree` by
   `Classification.localFactors`, so each is at most `N` and the connected
   value on each factor is reindexed along the occurrence equivalence.
2. The hypothesis `D.ECR2 x`: the endoscopic value for `D` equals the
   distribution of `B.packet x` at `s`.
3. `StarBounded.distribution B hx s f`, reversed: the distribution of the
   restricted packet `(StarBounded.table B N).packet x` at `s` equals that of
   `B.packet x`, by reindexing the sum along `StarBounded.occ`.

## Distinguished summands on the original packet

Assume `StarDistinguishedAt (StarBounded.cut N L) x`. Let `q` be a
presentation of `x` for `B` with `q.t = 1`, `C` induction data for `q` with
`R.Realizes q C`, and `S` a splitting of this realization. For a residual
occurrence `d` of `B.packet q.residual` a summand `b` over `d` with
`R.OnSummand q C S q.flipAll ⟨d,b⟩` is required.

The hypothesis is applied to the following data on the restricted assignment.

- The presentation `p = (StarBounded.presentation B N x).symm q`. It has the
  same residual key, Levi blocks, balance and placement data as `q`, so
  `p.t = q.t = 1`, and `StarBounded.presentation B N x p` is `q` by definition.
- The induction data `StarBounded.restrictCounts p hx C`. It has the summand
  types and labels of `C`; its correspondence is that of `C` composed with the
  occurrence equivalences at the residual key and at `x`. The residual key is
  in range by `StarBounded.residual_le p hx`, from the balance formula.
- Its realization `StarBounded.restrictRealizes p hx R C real` for the
  restricted operators.
- The splitting `fun c => S (StarBounded.rep p c)`. A restricted inducing class
  `c` and the class `StarBounded.rep p c` have the same underlying
  representation, and the induced representation of the restricted operators
  at `c` is `R.ind q (StarBounded.rep p c)`, so the maps of `S` are a splitting
  unchanged. No new splitting is chosen: the hypothesis quantifies over every
  splitting and is applied to the maps of the given `S`.
- The residual occurrence `⟨d, StarBounded.residual_le p hx⟩` of the restricted
  packet at the residual key.

The hypothesis supplies `b` and a proof `hb` of the restricted assertion
`OnSummand` at `p`, `p.flipAll` and `⟨⟨d,_⟩,b⟩`. This assertion is the
required one at `q`, `q.flipAll` and `⟨d,b⟩`, by unfolding definitions:

- The inducing class of `⟨d,_⟩` maps under `StarBounded.rep p` to the class
  `(B.packet q.residual).toSupport d`, with the same label.
- `StarBounded.operators` keeps the general linear data of `R`. At `p` it
  takes the parabolic model of `R` at `q`; at `p` and a Weyl element `z` the
  Weyl lift of `R` at `q` and `StarBounded.weyl p z`; and at `p`, `z` and a
  class `c` the normalized intertwining operator and the extension of `R` at
  `q`, `StarBounded.weyl p z` and `StarBounded.rep p c`.
  `StarBounded.weyl p p.flipAll` has the signs and the
  permutation of `q.flipAll`, and the residual representative is zero in
  both. Hence the self-map of the restricted operators at `p.flipAll` and the
  class of `⟨d,_⟩` is `R.selfMap q q.flipAll ((B.packet q.residual).toSupport d)`:
  the same normalized operator, composed with the same extension, acts on the
  summands.
- The summand inclusion is `(S ((B.packet q.residual).toSupport d)).inc b` in
  both assertions.
- The scalar is the pairing of the matched occurrence at the component of the
  flip. The pairing of an occurrence of the restricted packet is the pairing
  of the underlying occurrence of `B.packet x`; the restricted correspondence
  sends `⟨⟨d,_⟩,b⟩` to `C.matchOcc ⟨d,b⟩` together with the bound `hx`;
  and `p.component p.flipAll` is `q.component q.flipAll`, since the two
  presentations have the same placement map.

So the Lean proof returns the witness `⟨b,hb⟩` unchanged, and the kernel
checks the identification of the two assertions by definitional unfolding.
The option `maxHeartbeats 1500000` gives the elaborator room for this
unfolding.
