# Hilbert pullback for a pinned change of Levi

AGIKMS §1.7 defines the transported representation by pulling back along
inverse conjugation on the same space. The GL factors of §2.5 use the
signed permutation convention. This module compares those two actions
when the lift is given in block coordinates, allowing a residual group
and a character. The change of basis in `ArchimedeanPinnedBlocks`
produces an explicit isometry on the total Hilbert space.

Let $e$ and $f$ be product charts of the source and target Levis, $B$ a
signed block map and $\beta$ a continuous homomorphism from the target
residual group to the source residual group. `PullsBack` specifies the
coordinate hypothesis on a continuous homomorphism $\gamma$ from the
target Levi to the source Levi,

$$
  \gamma(f(B.\mathrm{act}(x),r))=e(x,\beta(r)).
$$

Let $D_j$ be block changes satisfying `Unpins`. The target `character`
at $f(b,r)$ is the product of the residual character $\eta(r)$ and the
characters of $D_j$ evaluated at $b_j$, indexed through the forward
permutation. The same character occurs in both actions.

`pinned_isometry` compares `permuteLevi` with the pullback by $\gamma$
multiplied by this character, for every unitary source action $\pi$.
Write $a$ for the group substitution in `permuteLevi`. Place the signed
antidiagonals of the flipped blocks in source order and take the identity
on the residual group, obtaining a Levi element $k$. The proof writes
an arbitrary target GL tuple as $B.\mathrm{act}(x)$ by surjectivity.
`Unpins.act` and the chart identity `source_read` then give
$k a(g)=\gamma(g)k$ for every target element. `inner_pullback` uses
$\pi(k)$ as the intertwiner, with inverse $\pi(k^{-1})$ and norm
preservation from unitarity.

`model_of_isometry` transports a completed block model by an isometry
of the total actions, taking identity maps on every factor in
`IsHilbertBlockModel.change`. Consequently `pinned_model` gives the very
same GL and residual factors for the pinned pullback as for the signed
permutation transport. The coordinate hypothesis on $\gamma$ is separate
from this Hilbert space argument.
