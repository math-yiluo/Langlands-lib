# Descent for the split double cover of the norm-one torus

`Langlands.Endoscopy.Cover.EndoscopicSL2.SplitDescentStatement` identifies
the two extensions in [descent](Descent.md) for the
[elliptic SL₂ cover](EndoscopicSL2.md). It specializes the restrictions
on the comparing character in Kaletha, *Covers of reductive groups and
functoriality*, §4.5, Proposition 4.5.1 and Remark 4.5.2, p. 65, and the
function transformation in §4.7, pp. 69–70. The genuine characters use
Definition 2.1.4, p. 10 (`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).

Let $E=F(\sqrt d)$ and $T=E^1$. The symmetric orbit construction
is that of Kaletha, *On L-embeddings and
double covers of tori over local fields*, §3.1, Definition 3.1.1,
pp. 1236–1237 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).
The exponent two gives the section $z\mapsto(z,[z])$. Under the local
class hypothesis the lift sign $\epsilon$ identifies the kernel with
$\mu_2(\mathbb C)$. With this identification the two extensions have maps

$$
 C\colon (z,[a])\longmapsto z,\qquad
 P\colon E^\times\longrightarrow T,\quad y\longmapsto y/\bar y.
$$

The kernel inclusion for $P$ is the scalar map. Swapping the coordinates
identifies the general pullback with `EllipticSL2.auxiliaryPullback`.
For an arbitrary twist $\eta$ the character on pairs $(x,y)$ is

$$
 \mu(x,y)=\epsilon(x)\eta(y)^{-1}.
$$

It satisfies `IsComparingCharacter` for the inclusion of $\mu_2$ and
$\lambda_1=\eta|_{F^\times}$, written `lambdaOne η⁻¹`. Anti-genuine
functions for $C$ are exactly `EllipticSL2.genuineSpace d` since each
sign is its own inverse. For $P$ they are `auxiliarySpace η⁻¹`.
The concrete linear equivalence `auxiliaryComparison` sends $f$ to the
function taking $y$ to $f(x)\mu(x,y)$ for every compatible lift $x$.

## Quotient topology

Give $E^\times$ a group topology, $T$ the subgroup topology, the orbit
quotient $E^\times/N_{E/F}E^\times$ the quotient topology, and each
pullback the subspace topology in the product. Given a continuous
χ-datum, projection and lift sign give a homeomorphism
$C\simeq T\times\mu_2(\mathbb C)$ of total spaces. The character
`rootChi` then belongs to `GenuineCharacter` for the cover, and for
continuous $\eta$ the character $\mu$ belongs to `GenuineCharacter`
for its pullback along $P$. These topological assertions require the
given continuity hypotheses. The algebraic extension in the
[factor comparison](EndoscopicSL2Comparison.md) alone does not supply them.
