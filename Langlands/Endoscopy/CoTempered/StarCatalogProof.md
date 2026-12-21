# Recognition and linear independence of Arthur block characters

`starCatalog` proves [StarCatalogStatement](StarCatalog.md) for a packet table
with `PacketCoordinates` and common `BlockModels` satisfying
`GroundCompatible`. Write
$\chi_{x,b}(w,d,a)$ for the trace of block $b$ at key $x$, with Weil
argument $w$, Deligne argument $d$ and Arthur argument $a$. The characters
are linearly independent over $\mathbb C$ at every key. For two keys, the
traces agree on all arguments with the same ground Weil image and the same
$d,a$ exactly when the labels coincide.

This is an auxiliary calculation for comparing individual summands as in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, Corollary 6.5.2 and Lemma
7.1.1, pp. 118–120 (arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The argument concerns the full Arthur characters. The scalar equation and
packet pairings in those results lie outside its scope.

## Independence at the base key

Fix a finite relation among the characters at the base key $x_0$ of
[PacketCoordinates](PacketStage.md). Form the complex group algebra of
$(W_{x_0} \times \mathrm{SL}_2(\mathbb C)) \times \mathrm{SL}_2(\mathbb C)$,
where $W_{x_0}$ is the Weil group of $x_0$. Only the labels in the finite
relation enter the argument.

`class_eq` shows that a module isomorphism gives a complex linear equivalence
intertwining the group actions. The equivalence forces the two dimensions to agree.
Writing the equivalence as an invertible matrix then gives equality of
Arthur classes. Faithfulness in `PacketCoordinates` forces the labels to
coincide. Thus the modules indexed by the finite set of labels in the
relation are pairwise nonisomorphic, and simplicity follows from the given
irreducibility.

The trace of a group algebra element agrees on the module and the original
matrix space by conjugation. On group elements this is the matrix trace.
Additivity and homogeneity extend the relation to the entire group algebra.
The [finite simple-module trace theorem](../../LinearAlgebra/FiniteSimpleTrace.md)
`FiniteSimpleTrace.eq_zero_of_sum_trace_eq_zero` now gives vanishing of
every coefficient. Indeed, one can test the relation on an algebra element
acting as the identity on one selected module and as zero on the others.
The selected coefficient times the positive dimension of that module
vanishes. This proves `base_independent` even for an infinite catalog.

## Transport and recognition

Write $e_x : W_x \simeq W$ for the Weil identification at $x$ supplied by
[BlockModels](../Classification/LocalBlockTwist.md), and $\chi_b$ for the
trace of the common model $\rho_b$. Its comparison with the block at $x$
is a change of basis. By invariance of trace under conjugation,
`BlockModels.trace` and `toCommon` give
\[
  \chi_{x,b}(e_x^{-1}(u),d,a)=\chi_b(u,d,a),\qquad
  \chi_{x,b}(w,d,a)=\chi_b(e_x(w),d,a).
\]
The same $e_x$ works for all labels. Thus evaluating a relation at $x$
on $e_x^{-1}(e_{x_0}(w)),d,a$ gives the relation with the same coefficients
at $x_0$ on $w,d,a$. These arguments range over the full source at $x_0$,
so `independent` follows without using `GroundCompatible`.

To prove [BlockTraceCatalog](GoodPartValues.md), `catalog` uses both
directions of `GroundCompatible`. Equal ground images imply equal common
coordinates, so equal labels give equal traces. Conversely, suppose the
traces for $b$ at $x$ and $c$ at $y$ agree on all pairs with equal ground
images. Given $w$ at $x$, choose $w'=e_y^{-1}(e_x(w))$. Equality of common
coordinates implies equality of ground images, so for every $d,a$ we have
\[
  \chi_{x,b}(w,d,a)=\chi_{y,c}(w',d,a)=\chi_{x,c}(w,d,a).
\]
The independent family at $x$ is injective. Hence $b=c$.
