# Determining roots from coroots on the common torus

In the comparison of endoscopic groups in Arthur, *A stable trace formula II. Global descent formulas*, §3, pp. 32–34, the roots on the dual side give coroots on the original side. The following criterion converts a comparison of those cocharacters into a geometric isomorphism when the groups share a split maximal torus.

`NormalizerActsIn i W` says that every torus automorphism induced by a normalizing point at the inclusion `i` acts on characters through the subgroup `W`. It holds for the Weyl image of `i` when the underlying scheme map is monic. `HasCorootSet i C` requires a root datum of this inclusion whose coroot range equals `C`.

Suppose both normalizers act through the same finite group. For two indices with the same coroot, write $f$ for its pairing with characters, and $x,y$ for the two roots. The reflections are $s(z)=z-f(z)x$ and $t(z)=z-f(z)y$. Since $f(x)=f(y)=2$, their product sends $z$ to $z+f(z)(x-y)$ and fixes $x-y$. Its $n$th power sends $x$ to $x+2n(x-y)$. Both reflections come from normalizing points, so some positive power of their product is the identity. Applying any integral linear functional and cancelling $2n$ gives equality on $x$ and $y$. Perfectness of the root datum pairing proves `NormalizerActsIn.root_eq`.

For connected reductive groups, `NormalizerActsIn.iso` reindexes their root data by the common coroot range. The preceding argument identifies the roots under this reindexing. The split common-torus isomorphism theorem now gives an isomorphism carrying the first torus inclusion to the second. This criterion requires both maximality hypotheses and the common finite action.
