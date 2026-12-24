# The common transport of paired normalizer products

This module proves `Langlands.Endoscopy.Weighted.Facet.PinnedTransportStatement`
(stated in `Langlands.Endoscopy.Weighted.FacetInitial`) as the theorem
`Langlands.Endoscopy.Weighted.Facet.pinnedTransport`. Compatible expansions in
the same simple words on matched initial pinnings realize a single transport.

## Statement proved

Let `C : PinnedData R P` and `E : PinnedData R Q` be pinned data over two
nonarchimedean local fields, in independent universes, with the same finite
residue field `k`. Let `b` be a bijection of their simple roots with
`C.Matched E b`, and assume `WaldspurgerGood N (ringChar k)` and
`Module.finrank ℤ D.X ≤ N`. Then for all words `w : Words R` and expansions
`e : C.Expansion w`, `e' : E.Expansion w` with `e'.b = e.b.trans b`, there is
one `t : Transport R k` with `e.chart.Realizes t` and `e'.chart.Realizes t`.

## Proof

The theorem is `pinnedTransport_of` of
`Langlands.Endoscopy.Weighted.FacetTransportProof`, applied to proofs of its
two hypotheses.

* `PinnedWordSignStatement`: `PinnedWordSign.pinnedWordSign` of
  `Langlands.Endoscopy.Weighted.PinnedWordSignGroup`. Its proof identifies
  each pinned group with a Chevalley model built from integral `SL₂`-data. It
  then compares the integral matrices $n_wE_in_w^{-1}$ of the two data in one
  block diagonal Lie algebra (`Langlands.Endoscopy.Weighted.PinnedWordSignMatrix`).
* `PinnedLiftGaloisStatement`, in both universes: `pinnedLiftGalois` of this
  module. It is `KostantGalois.point_simpleLift` of
  `Langlands.Endoscopy.Weighted.KostantLiftGalois` for the unit coefficients
  `fun _ => 1`, whose compatibility condition holds trivially. The theorem
  needs the torus of the Galois pinning to be affine over `F`. The torus
  becomes split over the separable closure, so it is a torus over `F`
  (`LeviHeightProof.isTorus_torus`) and hence affine
  (`SplittingAssembly.isAffine_of_isTorus`).

The reduction `pinnedTransport_of` uses the Waldspurger bound only to make the
order of the Weyl group invertible in the separable closures. It then follows
the outline of `Langlands.Endoscopy.Weighted.FacetInitial`, which is derived
from Waldspurger, `waldspurger-2009-changement-integrales-ponderees`,
§§1.1–1.5. A realizing Galois element acts on the conjugator through its
correction, a torus point times a word of simple lifts, and the same word
serves both groups. The torus factors give the torus and tangent clauses and
the matched graded terms. Galois transport of the simple lifts and the common
sign $\pm1$ of the word vectors give one graded piece and residue for both root
multipliers. The correction, and hence the transport, does not depend on the
choice of the realizing element.
