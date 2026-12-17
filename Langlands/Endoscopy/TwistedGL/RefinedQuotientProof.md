# A common inversion chart for the two radical quotients

`Langlands.Endoscopy.TwistedGL.refinedQuotient` proves
[`RefinedQuotientStatement`](RefinedQuotientStatement.md). The key observation
is that a permutation of whole blocks preserves the order of the entries
inside each block. Subdividing those blocks therefore leaves the matrix
permutation and its inverted pairs unchanged.

## The inclusions and the homeomorphism

Write $D=B.\mathrm{flatten}(S)$ and let $\tau$ be the refinement of $\sigma$.
Use $U,V$ for the upper radicals of $B,D$ and $U',V'$ for the corresponding
`targetRadical` subgroups. By `Parabolic.flattenedUnipotentComparison`, $V$
is the preimage in the coarse parabolic of the product of the inner radicals.
Every element of $U$ projects to the identity, so `Parabolic.radicalInPreimage`
gives $U\le V$. By `permutedShape_flatten` the same argument applies after
permuting the blocks. Conjugating that inclusion by the inverse of the common
signed representative $w$ from `refined_weylRepresentative` gives $U'\le V'$.

Let $\pi=B.\mathrm{blockPermutation}(\sigma^{-1})$ and let $N_\pi$ be its
inversion subgroup. The identity `refined_blockPermutation` allows
`chart_at_permutation` to express the refined `Unnormalized.inversionQuotientChart`
with the same domain as the coarse chart. Denote the two homeomorphisms by

$$
 b:N_\pi\to (U\cap U')\backslash U',\qquad
 c:N_\pi\to (V\cap V')\backslash V'.
$$

Both send $a$ to the class of $s(a)=w^{-1}aw$ in their respective quotients.
Define $e=c\circ b^{-1}$. Given any $x\in U'$, choose $a$ with $b(a)=[x]$.
Then $x s(a)^{-1}\in U\cap U'$ by `QuotientGroup.rightRel_apply`. This element
also belongs to $V\cap V'$, so $e([x])=c(a)=[x]$ in the refined quotient.
This proves the formula for every representative without assuming normality.

## The measure identity

For a σ-finite Borel measure $\mu$ on the field, let $\nu$ be the image of
$\prod_{r\in\mathrm{InversionRoot}(\pi)}\mu$ under the inverse of
`inversionCoordinates π`. By `Unnormalized.inversionMeasure_eq_map` the two
inversion measures are $b_*\nu$ and $c_*\nu$. All three homeomorphisms are
Borel measurable. Since $e\circ b=c$, `Measure.map_map` gives
$e_*(b_*\nu)=c_*\nu$ exactly. This uses the same product measure throughout
and requires no translation invariance of $\mu$.

## Relation to the twisted integral

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Lemma 3.4.1(1), pp. 69–70, and Theorem 3.4.2, Step 3, p. 76.

For $B,D$ corresponding to $\theta(P),\theta(P_1)$, conjugating the paper's
representatives by $w^{-1}$ gives the quotient convention used here. The lemma
identifies the quotients by inclusion. The measure identity makes explicit
the comparison of integration domains with their measures used in Step 3.
The proof concerns these domains and measures alone.
