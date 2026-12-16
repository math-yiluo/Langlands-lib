# Simultaneous induction on the standard degree

`Langlands.Endoscopy.Classification.stagedInduction` proves
[`StagedInductionStatement W`](Induction.md) for any group `W` with a topology.
Fix a proof of `StandardDescentStatement (Quadratic W)`, a family `C : Claims W`
and the nine implications `C.Steps`. The result is `C.Conclusion G` for every
index `G`. The claims remain abstract, so an application must supply the packet
constructions and comparisons that justify the steps.

## The two degree ranges

Write $N(G)$ for the [standard degree](StandardDegree.md). The first part of
standard descent gives well-founded induction on `Index.Smaller`. At $G$ the
induction hypothesis `below` supplies the full conclusion for every $K$ with
$N(K)<N(G)$, across all families.

The key observation is that for any $H$ with $N(H)\le N(G)$,

$$N(K)<N(H)\le N(G) \quad\Longrightarrow\quad N(K)<N(G).$$

Thus `below` restricts to `C.Below H`. The local argument `early` applies
`restricted` and then `tempered` at $H$ using this restriction. It works even
when $H$ belongs to a different family of the same degree as $G$. In degree
zero the smaller range is empty and the same two implications apply.

The two ranges correspond to AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

* For Hypothesis 1.10.4 (pp. 32–33), take `Relations` on tempered parameters
  from `early` at $G$. Project `AllParameters` from `below` at every strictly
  smaller index. The residual inequality in the second part of standard
  descent then gives `LeviPackets` by specialization to each proper Levi's
  classical residual index.
* For Hypothesis 5.1.1 (p. 97), take the tempered conclusion from `early` at
  **every** $H$ of degree at most $N(G)$. Keep the packet pairing, both
  character relations, multiplicity freedom and tempered membership. This
  uses no full conclusion at degree $N(G)$.

## Completing the current degree

The `co` step uses both hypotheses and the residual packets. With the
co-tempered stage in hand, `prepare` gives the induction and disjointness
properties needed by `bridge` to obtain the co-tempered distributional
relations. For each parameter, the proof takes `Relations` from the tempered
stage if possible, then from the co-tempered relations if applicable. Only
when both tests fail does it use `general`. This covers parameters satisfying
both tests without requiring the two ranges to be disjoint.

Having obtained `AllParameters G`, the proof applies `late`, `unitarity`
and `finalComparison` in order and collects the eleven conjuncts of
`Conclusion G`. In particular, the spectral result at $G$ never enters
`early` at its own degree.
