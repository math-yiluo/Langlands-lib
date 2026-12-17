# The stack of Higgs pairs and its characteristic map

In §§4.2.1–4.2.3 of *Le lemme fondamental pour les algèbres de Lie*,
pp. 57–58, Ngô describes a Higgs field by a map into the quotient
$[\mathfrak g_D/G]$. The characteristic morphism is induced by the
invariant map $\mathfrak g_D\to\mathfrak c_D$. Here $X$ is a scheme over
$B$, $G$ a group scheme over $X$, and $V$ an $X$-scheme with a left
$G$-action. The construction applies to any invariant $\chi:V\to C$
over $X$. This includes the form of the construction needed for
$V=\mathfrak g_D$ and $C=\mathfrak c_D$.

## Families and descent

`higgsStack X G V` reindexes the quotient pseudofunctor along
$S\mapsto S\times_B X$. For each $S$, `higgsStackEquivalence` identifies
the fibre with `Higgs X G V S`. In fact, both descriptions use a left
fppf torsor for the pulled-back group and an equivariant map from its
total space into the pulled-back $V$. `HiggsPair.quotientEquivalence`
identifies the objects and the arrows preserving that map, and the
remaining equivalence lifts the morphism universe.

`Higgs.restrict` uses the quotient pseudofunctor's restriction,
including the identification between the two pullbacks of the target.
It induces `Bun.restrict` on the underlying bundles. If $G$ is affine
over $X$, `higgsStack_isStack` follows from fppf descent for the quotient
and preservation of covers and pullbacks by base change to $X$.

## The invariant on families

`characteristicParameter_fac` computes the characteristic section
after precomposition with the torsor projection. The result is the
field map followed by projection to $V$ and then $\chi$. For a change
of parameters $S\to T$, the projection of the restricted field to $V$
agrees with the original one after pulling back the torsor.
`characteristicParameter_restrict` applies the formula on both sides
and cancels the fppf projection.

The characteristic section is constant on isomorphism classes.
The restriction formula therefore gives a natural transformation
`characteristicMap` from the presheaf of isomorphism classes of
`higgsStack X G V` to `base X C`. The equality `characteristicMap_class`
recovers the section of a given pair. The presheaf of classes is taken
before sheafification. No representability of the base or algebraicity
of the stack is assumed or proved here.
