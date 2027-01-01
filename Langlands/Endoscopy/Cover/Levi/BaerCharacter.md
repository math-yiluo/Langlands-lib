# Genuine characters on the two factors and their product

`Langlands.Endoscopy.Cover.BaerCharacterStatement` uses the partition
`A.IsPartition B D e` and the map $m$ given by `BaerComparison.merge` in
`Levi.Baer`. Write $p_A,p_B,p_D$ for the projections to $T(F)$. The
sources are T. Kaletha, *On L-embeddings and double covers of tori over
local fields*, AJM 148 (2026), §3.2, Definition 3.2.1 and Fact 3.2.2,
pp. 1240–1241, and Remark 6.4.6 pp. 1284–1285
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`),
and Fintzen–Kaletha, *Supercuspidal representations and types via double
covers and the Fourier–Weil representation*, arXiv:2611.31396v1,
proof of Theorem 4.7.1, p. 66 (`fintzen-kaletha-fourier-weil-2611-31396-v1`,
SHA-256 `d21ac661480aae60dc0e15241516088e2c4011b3f3fefa9b67461265983961a2`).

## Descent and ordinary twists

All characters are continuous, with values in $\mathbb C^\times$.
`GenuineOnPair` means the standard inclusion on each separate central
sign. `DescentLaws.descent` says that this condition on a character of
$A_\pm\times_{T(F)} B_\pm$ is equivalent to being the pullback by $m$
of a unique genuine character on $D_\pm$. The inclusion on each sign
makes the diagonal trivial, and $m$ is an open quotient with this kernel.
For any genuine $\alpha,\beta$ on the two covers, `product` gives a
unique genuine $\theta$ satisfying `IsProduct`, namely

$$\theta(m(x,y))=\alpha(x)\beta(y)\qquad (p_A(x)=p_B(y)).$$

`twistGenuine` multiplies a character by an ordinary character pulled back
along the projection. Thus twists by $\xi,\eta$ in the two factors twist
$\theta$ by $\xi\eta$. Opposite twists cancel. `ambiguity` gives the
converse for any specified factorization. A second pair gives the same
product precisely if it arises by a unique $\xi$ on the first factor and
$\xi^{-1}$ on the second. This is the torus character calculation underlying
the twisting ambiguity on p. 1284. The quotients of two genuine characters
are trivial on the signs, so they descend to ordinary characters. Equality
of products requires these ordinary characters to be inverses.

## Character families

`DataLaws` includes `CharacterFormulas` for each of the three data. It
asserts that continuous χ-data restrict to continuous χ-data on each
summand and that the three `HasChiCharacter` identities imply the above
formula on every pair. For continuous ζ-data the two restrictions also
give continuous ζ-data, and the ordinary character on the union is their
product. These are the two orbit product identities evaluated with the
signed and unsigned presentations respectively. For a change from $\chi$
to $\chi'$, `change` twists the full genuine character by the product of
the two ordinary characters attached to the restrictions of
$\chi'/\chi$. This makes the change explicit even when the restrictions
change simultaneously.

The first assertion works in any characteristic with the three
`IsDoubleCover` inputs and a comparison satisfying `Laws`, as provided by
`BaerDecompositionStatement` for a torus and a common finite Galois
normed extension of the locally compact nontrivially normed base field.
In characteristic zero the second assertion supplies the covers and
comparison as well when that extension splits the torus. Empty summands
and repeated labels are allowed. In the application on p. 66 one takes the
internal roots and the complement, then identifies the character on the
complement with a pullback. That identification, the root partition,
triviality on the unramified splitting and the comparison of parameters
are separate from these assertions.
