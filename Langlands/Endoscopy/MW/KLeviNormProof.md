# Proof of the disjoint union and forward comparison

`kLeviNorm` proves `KLeviNormStatement`, the disjoint union of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume 1, I.1.11, p. 17, and the componentwise comparison of I.3.3,
p. 60 on the domain of I.1.8, p. 12.

`KSpace.pairsEquiv` moves the component index between the outer sum and
the source point. The correspondence proof is unchanged in both directions.
Unpacking a pair yields a nonempty component and packing one gives the
converse. Right cancellation of the origin followed by monicity of the
ordinary Levi inclusion proves injectivity of an endoscopic Levi chart.

Apply `leviNorm` at each retained index with its two Weyl conditions and
alignment. Its geometric and rational conclusions use exactly the
component of `KLeviSpace.embed`. The ambient $D$ condition includes
ambient strong regularity, and the forward implication in `leviNorm`
gives sufficiency. Use that implication on `StrongPairs` and combine
injectivity of the endoscopic map with `KLeviSpace.embed_injective` to
obtain the embedding of pairs.
