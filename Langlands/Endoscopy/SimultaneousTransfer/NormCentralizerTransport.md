# Transport of the centralizer correspondence

`NormData.CentralizerPair` tests the [stabilizer norm graph](../Transfer/CentralizerNorm.md)
via [NormChart.CentralizerPair](NormCentralizerMap.md)
on the scalar extensions of four rational points. This is the pointwise
condition on the map in [LocalTransfer](MatchingRows.md). The construction
uses the conventions of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.1.8 pp. 11–12, I.2.4 pp. 34–35 and I.3.3 p. 60
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

In characteristic zero `NormData.CentralizerPair.unique` proves uniqueness
of the target element given the two twisted points and the source element,
assuming a source regular model. Indeed the model passes to the algebraic
closure by [StableClassRestriction](StableClassRestriction.md). Apply
geometric uniqueness and injectivity of scalar extension.

For [aligned norm charts](../MW/LeviNorm.md),
`MW.LeviNorm.Aligned.centralizerPair` carries the relation forward. If the
inclusions are $p\mapsto i(p)z$ and $\delta\mapsto j(\delta)w$, the induced
map on the other two entries is $(b,v)\mapsto(i(b),j(v))$.
The argument for the twisted points is the change of parameter and
conjugators in [LeviNormProof](../MW/LeviNormProof.md). With these same
conjugators the two ordinary coordinates transform by the torus
isomorphisms in the alignment. Those isomorphisms commute with the norm,
and the shift of origins occurs only in the parameter for the twisted
points. `Aligned.rationalCentralizerPair` follows by naturality of scalar
extension. These transport results need no regularity hypotheses. They
presuppose alignment and do not assert that a map on rational points is
surjective or preserves Haar measure.
