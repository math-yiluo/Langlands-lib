# Kernel products of reductions: existence, symmetry and restriction

Let $j:J\to K$ be a map of commutative group schemes on a scheme $X$ over $B$.
For a test scheme $T$ over $B$, a reduction in `picardKernelFiber X j T` is a
$J$-torsor $P$ on the family $T\times_B X$ with a $J$-equivariant map
$a:P\to K$. Here $J$ acts on $K$ by translation through $j$
(`kernelAction`). A kernel product of reductions $R$ and $S$
(`IsKernelProduct`, in `Langlands.Ngo.Hitchin.PicardKernel`) is a reduction
$Q$ together with a contracted product $D$ of the torsors $R.P$ and $S.P$ and an
isomorphism of $D$ with $Q.P$. Under this isomorphism the map of $Q$, composed
with the quotient map $R.P\times S.P\to D$, is the pointwise product
$(r,s)\mapsto a_R(r)\cdot a_S(s)$ in $K$. This module proves three facts about
kernel products. They exist; they are symmetric up to isomorphism; and they
restrict along maps of test schemes. All declarations are in the namespace
`Langlands.Ngo.Hitchin.KernelProduct`.

## Translation

`inc X j T` is the homomorphism $J\to K$ after base change to the family
$T\times_B X$. `translate` identifies the kernel action after base change:
$g\cdot a=j(g)\cdot a$ for points $g$ of $J$ and $a$ of $K$, the product being
taken in the base-changed group scheme $K$. The proof compares both sides
through the bijection `TwistBaseChange.point` with points over the base
(`point_smul`, `kernelAction_apply`, `point_binary`, `point_map`).

## Existence

`exists_isKernelProduct`: if $J$ is affine over $X$, any two reductions $R,S$ on
$T$ have a kernel product. Affineness is stable under base change, so the
base-changed $J$ is affine over the family. Then
`Langlands.GroupScheme.FppfTorsor.twistedTorsorStatement` gives, through
`ContractedProduct.nonempty`, a contracted product $D$ of $R.P$ and $S.P$. The
map $(r,s)\mapsto a_R(r)\cdot a_S(s)$ is natural in the test. By `translate` and
commutativity of $K$ it is balanced: replacing $r$ by $h\cdot r$, or $s$ by
$h\cdot s$, multiplies the value by $j(h)$. `ContractedProduct.existsUnique_desc`
then descends it to a map $c:D\to K$. Equivariance of $c$ is checked locally
on lifts to $R.P\times S.P$ (`ContractedProduct.local_lift_ext`). The kernel
product is $D$ with $c$, and the isomorphism is the identity.

## Symmetry

`nonempty_iso_swap`: if $Q$ is a kernel product of $R$ and $S$, and $Q'$ one of
$S$ and $R$, then $Q\cong Q'$ as reductions. The isomorphism of torsors is
$D\cong D'$ given by `ContractedProduct.braiding`, composed with the two given
isomorphisms. It is compatible with the maps to $K$ because both maps agree on
lifts (`ContractedProduct.hom_ext`, `ContractedProduct.lift_braiding_assoc`),
where commutativity of $K$ gives $a_R(r)\cdot a_S(s)=a_S(s)\cdot a_R(r)$.

## Restriction

* `pullback_map_mul`: base change of maps into a group scheme $M$ commutes with
  pointwise products. That is, $x\circ c^*(\alpha\cdot\beta)=(x\circ
  c^*\alpha)\cdot(x\circ c^*\beta)$, computed through `TwistBaseChange.point`.
* `targetComparison_hom_eq`: the comparison
  `QuotientObject.targetComparison` between iterated and direct pullbacks of a
  group scheme $G$ is the underlying map of the group comparison
  `Descent.pullbackComparison`. Both agree after the first projection.
* `targetComparison_mul`: consequently the comparison is multiplicative
  (`MonObj.mul_comp`).
* `isKernelProduct_reindex`: for $f:T'\to T$, if $Q$ is a kernel product of $R$
  and $S$ on $T$, then the reindexed reduction $f^*Q$ is a kernel product of
  $f^*R$ and $f^*S$ on $T'$. The contracted product is the pullback of $D$ along
  the induced map of families, with its group changed along
  `FppfTorsor.groupComparison` (`ContractedProduct.pullback`,
  `ContractedProduct.changeGroup`). The isomorphism is the reindexed one. The
  product formula is obtained from the formula on $T$, evaluated on the
  universal pair of points. It is then transported by `pullback_map_mul` and
  `targetComparison_mul`.
