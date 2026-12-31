# Quasi-split transfer at infinite places

The four propositions in `Arch.Weil` concern the quasi-split comparisons of
Langlands and Shelstad, *On the definition of transfer factors* (1987),
§1.2(iv)(a), Theorem 3.7.A and the following remark, Lemmas 4.1.A and 4.1.C.

Take a characteristic-zero field $F$ isomorphic to $\mathbb R$ or
$\mathbb C$, a separable closure $K$ and the fixed data of
[Weil.IsQuasiSplitTransferData](WeilRelativeStatements.md). These include
a continuous dense map $W\to\operatorname{Gal}(K/F)$, pinned dual groups,
sections and the correspondence on tori. In particular the extension of
the dual of $H$ comes with its L-group presentation. Use the product of
[ArchFactors](ArchFactors.md)
$$
 D_i=\Delta_I(i)\Delta_{II}(i)\Delta_{III_1}(i)\Delta_{III_2}(i)\Delta_{IV}(i)
$$
at a pair $i=(h_i,g_i)\in H(F)\times G(F)$, with sign evaluation in
$\Delta_I$ and $\Delta_{III_1}$. The absolute value argument is arbitrary.
For the usual local formula take the real absolute value or the complex
modulus, with `placePower` accounting for the complex square.

* `DeltaZeroIndependenceStatement` says that, for strongly regular $g_i$,
  $D_i$ is the same for any two `Arch.IsQuasiSplitChoice` witnesses. Thus
  the embedding, $a$-data, $\chi$-data and other choices in a witness may
  vary while the fixed data are held constant.
* `RelativeFactorIndependenceStatement` says that the relation
  `Arch.IsRelativeFactorValue` giving $r_{ij}=D_i/D_j$ is single-valued
  for strongly regular $g_i,g_j$.
* `RelativeFactorTransitivityStatement` says that any three such values
  satisfy $r_{12}r_{23}=r_{13}$ for strongly regular $g_1,g_2,g_3$.
* `DeltaZeroConjugacyStatement` takes **ordinary local data** as in
  §1.2(iv)(a), p. 5. For strongly regular $g_i$, conjugating $h_i$ under
  $H(K)$ and $g_i$ under $G(F)$ leaves $D_i$ unchanged.

The first three assertions allow the general matrix datum and central class
in the fixed data. The fourth uses `StandardEndoscopicDatum` for the
untwisted group with trivial central class. As in
[WeilLocalConjugacy](WeilLocalConjugacy.md), one can then adjust $s$ by
a central element to get a fixed lift on the dual torus. This lets the
pairing in §3.4 kill the extra class from rational conjugation, whose
image on the original torus is trivial. The rational conjugator itself
need not lift to $G_{\rm sc}(F)$.

The comparisons concern given witnesses. This module states no existence
of witnesses and gives no proofs.
