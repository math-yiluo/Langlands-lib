# Proof of the localization comparison for standard Levis

`pinnedCentreLocalization` proves
[PinnedCentreLocalizationStatement](PinnedCentreLocalization.md) from
[centreLocalization](CentreLocalizationProof.md). This applies the
permutation lattice argument of Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2,
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`,
VI.6.1, printed p. 705, to the localization factors of VI.6.2, pp. 706–707.

Write $Y$ for the character lattice of the dual maximal torus and
$p:Y\to M$ for the given equivariant surjection onto the character
module of the centre. The kernel of the pinned action on $Y$ contains
the open kernel of the based action, hence is open.

Restrict the linear independence of the simple coroots to $S$. The
construction `Module.Basis.span` gives a basis of their integral span.
Transport it to $\ker p$ by the given equality of submodules.
Under the inclusion in $Y$ the basis vector indexed by $i$
remains the coroot at $i$.

The left action on $Y$ uses the coweight map of $s(g^{-1})$. This
is the inverse of the coweight equivalence of $s(g)$, so the coroot
compatibility of $s(g)$ gives
$$
g\alpha_i^\vee=\alpha_{s(g)i}^\vee.
$$
Stability keeps the new index in $S$, so the kernel has a permuted
basis. With this basis `centreLocalization` gives an additive equivalence
from the degree-one localization kernel for the centre to that for the
torus. Its formula on underlying cohomology classes is exactly the one
induced by precomposition with $p$, namely `coeffMap` in degree one for
`dualCharacterMap`. Applying `Nat.card_congr` to the underlying
equivalence gives the equality of kernel orders. The torus side depends
only on the pinned action, so the same order works for the full base
and for each stable subset with such a presentation.
