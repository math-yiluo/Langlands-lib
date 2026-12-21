# The quadratic field in the endoscopic datum of SL₂

The toral example of T. Kaletha, *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, Examples 3.14 and 3.37 (pp. 65 and 74), uses the two cosets
of $W_E$ in $W_F$ for a quadratic extension $E/F$. This module constructs the
subgroup needed by `SL2EllipticTorus.datum` in
`Langlands.Endoscopy.Data.SL2EllipticTorus` and identifies it for actual
local Weil groups.

## Stabilizer and degree

Let $\tau:E\hookrightarrow K$ be an $F$-embedding, and let $q:W\to
\operatorname{Aut}_F(K)$ be a continuous homomorphism, with the Krull
topology on the automorphisms. `weilStabilizer τ q` is the inverse image of
the pointwise stabilizer of $\tau(E)$. By `mem_weilStabilizer`, its elements
are exactly the $w$ satisfying $q(w)\circ\tau=\tau$.

For finite $E/F$ this subgroup is open. When $K/F$ is Galois and $q$ has
dense image, its index is $[E:F]$. Indeed `AlgHom.equivFieldRange`
identifies $E$ with the intermediate field $\tau(E)$, so its fixing subgroup
is open and has that index by Galois theory. The pullback preserves the
index because every open coset meets the dense image. The proof uses
`subgroup_index_comap_of_denseRange` from
`Langlands.LocalFactor.DeligneHenniartVirtualReduction` for this last step.

When $[E:F]=2$, `quadraticDatum` applies the matrix construction to this
open subgroup of index two in the topological group $W$. It is independent
of $\tau$. In fact $\tau(E)$ is quadratic, hence normal over $F$. For a
second embedding $\upsilon$ the embedding $\upsilon\circ\tau^{-1}$ of
$\tau(E)$ into $K$ therefore has image $\tau(E)$. Equality of the fixing
subgroups gives equality of the data. The Weyl lift acts trivially on the
stabilizer and by the chosen Weyl representative on its other coset.

## Local specializations

`localQuadraticDatum` uses `Weil.Local.SepClosed.localProjection` for a
nonarchimedean local field with specified separable closure. Density comes
from `localProjection_denseRange`.

For a map of p-adic fields, `weilStabilizer_eq_extensionWeilMap_range`
identifies the stabilizer for the chosen embedding into the algebraic closure
with the range of the actual extension Weil map. This follows from
`extensionWeilMap_range` and `extensionGaloisMap_range` in
`Langlands.Weil.Local.ExtensionWeil` and `Langlands.Weil.Local.ExtensionGalois`.
In degree two `padicQuadraticDatum_eq` consequently identifies the datum
formed directly from that range with `quadraticDatum`.
