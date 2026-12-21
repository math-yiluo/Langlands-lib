# The endoscopic character on the coroot lattice

Langlands–Shelstad, *On the definition of transfer factors*, §§3.1 and 3.4,
use the image of $s_T$ in the dual of $T_{\rm sc}$ in the Tate–Nakayama
pairing. This module derives the fixed point used by
`TransferFactor.IsDeltaIIIOneValue` from the embedding of the dual torus
and the action of the Weil group.

## Restriction

Let $K$ be a separable closure of $F$. Fix a maximal torus $T$ and a simply
connected cover of the derived group as in `AlgebraicFundamentalGroup.Choice`.
Write $r$ for `a.corootMap K`, the map on geometric cocharacters induced by
$T_{\rm sc}\to T$. Take `e : DualTorusEmbedding D (a.lattice K)` and assume

* every character of the cocharacter lattice whose image under $e$ lies in
  the ambient dual centre is trivial on the image of $r$,
* $q:W\to\operatorname{Aut}_F(K)$ has dense image, and
* `e.Realizes` holds for each $w$, with lattice map given by $q(w)^{-1}$.

Then `DualTorusEmbedding.fixedScRestriction` is the Galois-fixed character
$y\mapsto s_T(r(y))$. Its underlying character is definitionally
`TransferFactor.scRestriction F K a e.sT`. The construction uses
`a.corootMap_galois` for equivariance and `e.fixedRestriction` to cancel
the central discrepancy and extend invariance from the dense image.

For the continuity step, `LocalDuality.isLocallyConstant_torusAction`
applies `torusLatticeGaloisContinuity` to a torus split over $K$. Its action
is trivial on the open subgroup fixing a finite subextension and hence
constant on each coset. Composing with evaluation at $y$, then $r$ and
$s_T$, gives the required continuous functions on the Galois group.

## Pairing

For a nonarchimedean local field, `isDeltaIIIOneValue_iff` removes the
existential choice of fixed point in the quasi-split formula. Equality of
the underlying characters implies equality of the fixed points. Thus the
value is $v$ precisely when some matching invariant class pairs to $v^{-1}$
with this restriction. By torus duality such a pairing always exists for a
given class, so `exists_isDeltaIIIOneValue_iff` reduces existence of the
value to existence of the class. The construction assumes the embedding
conditions above and makes no assertion of uniqueness of the invariant class.
