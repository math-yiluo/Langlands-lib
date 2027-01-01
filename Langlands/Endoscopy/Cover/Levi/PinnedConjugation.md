# Transport of a pinned simple root by a Tits representative

Kaletha, *On L-embeddings and double covers of tori over local fields*,
AJM **148** (2026), §6.2, p. 1280, uses preservation of the inherited
pinning when the relative Weyl twist is composed with the ambient pinned
action. He cites Springer (1981), Proposition 11.2.11, or (2009),
Proposition 9.3.5. `LeviPinnedConjugationStatement` isolates the individual
root-map identity needed there. It is formulated using the split group
and pinning alone, so there is no restriction to a complex dual group.
The source is `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

Let $l$ be a reduced word in the simple roots of the pinning, with Weyl
product $w$, and let $a,c$ be simple with $w(a)=c$. Write $n$ for the
product, in list order, of the actual `SplitPinning.titsNormalizerPoint`
lifts. The conclusion is an equality of morphisms from the additive group,
$$
\operatorname{Int}(n)\circ x_a=x_c,
$$
where $x_i$ is normalized by the root vector of the pinning. The equality
fixes the parameter, including its sign. The rightmost letter acts first.
The length `RootBase.len` counts positive roots made negative by the Weyl
element. The representative is attached to a reduced word, since inserting
a pair of equal letters can introduce a coroot value at $-1$.

In the application, the ambient pinned action first carries an internal
simple root to an ambient simple root $a$. If the relative Weyl element
then sends $a$ to an internal simple root $c$ which is also ambient simple,
this formula gives the required transport of that root map. The identity
does not itself construct the subgroup or prove that its simple system
has this property.
