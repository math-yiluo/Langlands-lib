# Morphisms with Zariski-closed graphs on rational points

Module `Langlands.AlgebraicGeometry.ClosedGraphMorphism`, namespace
`Langlands.AlgebraicGeometry`. Here `K` is a field. Schemes over `K` are objects of
`Over (Spec (CommRingCat.of K))`, with product `X ⊗ Y` (the fibre product over
`Spec K`, with projections `fst X Y`, `snd X Y` and pairing `lift`). A rational
point is a morphism `RationalPoint K X` over `Spec K` from the base to `X`.

## Results

- `quasiCompact_of_rationalPoint q`: every morphism `q : Spec K ⟶ T` is
  quasi-compact, because `Spec K` is a one-point space and finite sets are
  compact.

- `exists_hom_of_isClosed_graph f C hC hCf` (closed graph theorem on rational
  points). Let `K` be algebraically closed of characteristic zero, let `X` be
  smooth and `Y` proper over `Spec K`, and let
  `f : RationalPoint K X → RationalPoint K Y` be any map. Suppose that `C` is a
  closed subset of the underlying space of `X ⊗ Y` such that a rational point `q`
  of `X ⊗ Y` has its underlying point in `C` exactly when `q = lift p (f p)` for
  some `p`. Then there is a morphism `g : X ⟶ Y` over `Spec K` with `p ≫ g = f p`
  for every rational point `p`.

- `homOfIsClosedGraph f C hC hCf`: the morphism `X ⟶ Y` of the previous result,
  chosen with `Exists.choose`; `comp_homOfIsClosedGraph` records
  `p ≫ homOfIsClosedGraph f C hC hCf = f p`. The morphism is unique when `X` is
  reduced and `Y` separated, but the module does not prove this.

## Proof of `exists_hom_of_isClosed_graph`

Let `T = X ⊗ Y`.

1. *Reduced subscheme.* Let `Z` be the closed subscheme cut out by
   `Scheme.IdealSheafData.vanishingIdeal C`, with closed immersion `ι` into `T`.
   It is reduced (`ReducedSubscheme.isReduced_vanishingIdeal_subscheme`) and the
   range of `ι` is `C` (`ReducedSubscheme.range_subschemeι_vanishingIdeal`). View `Z`
   over `Spec K` through `ι`, and let `π = ι ≫ fst X Y : Z ⟶ X`.

2. *Rational points of `Z`.* A rational point of `T` whose underlying point lies
   in `C` factors through `ι` (`ReducedSubscheme.exists_lift_vanishingIdeal`; the
   point is quasi-compact by `quasiCompact_of_rationalPoint`, and `Spec K` is
   reduced). Conversely, every rational point `z` of `Z` gives the rational point
   `z ≫ ι` of `T`, whose underlying point lies in `C`. So `z ≫ ι = lift p (f p)`
   for some `p`, and then `z ≫ π = p`.

3. *`π` is bijective on rational points.* If `z ≫ π = z' ≫ π`, write
   `z ≫ ι = lift p (f p)` and `z' ≫ ι = lift p' (f p')`. Then `p = z ≫ π = p'`, so
   `z ≫ ι = z' ≫ ι`, and `z = z'` because `ι` is a monomorphism. Every `p` is
   `z ≫ π`, where `z` is a lift of `lift p (f p)`, which lies in `C`.

4. *`π` is an isomorphism.* The projection `fst X Y` is a base change of the
   proper `Y ⟶ Spec K` (`Over.isPullback_of_binaryFan_isLimit`), so it is proper,
   and `π = ι ≫ fst` is proper. It is injective on rational points, hence locally
   quasi-finite (`locallyQuasiFinite_of_injective_rationalPoints`). Mathlib's form
   of Zariski's Main Theorem, `IsFinite.of_isProper_of_locallyQuasiFinite`, makes
   it finite. Since `Z` is reduced, `X` smooth and `π` bijective on rational
   points, `isIso_of_isFinite_of_bijective_rationalPoints` makes `π.left` an
   isomorphism.

5. *The morphism.* Let `g` be `π⁻¹ ≫ ι ≫ snd X Y` on underlying schemes. It lies
   over `Spec K` because `π`, `ι` and the projections do. Then `π ≫ g = ι ≫ snd`.
   For a rational point `p`, choose `z` with `z ≫ π = p`, so `z ≫ ι = lift p (f p)`
   by step 2. Hence `p ≫ g = z ≫ ι ≫ snd = lift p (f p) ≫ snd = f p`.

## Provenance

This is the algebraic half of J.-P. Serre, *Géométrie algébrique et géométrie
analytique*, Ann. Inst. Fourier 6 (1956), §8, Proposition 8 (printed p. 13;
literature ID `serre-1956-gaga`, SHA-256
`9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`; printed page
`p` is PDF page `p + 1`). There, a holomorphic map `f : X → Y` between algebraic
varieties whose graph is Zariski locally closed is regular. Serre shows that the
projection of the graph to `X` is a bijective regular map that is an analytic
isomorphism, and that such a map is biregular (Proposition 9). The Lean proof
needs no analytic input. The graph is closed and `Y` is proper, so the
projection is finite (Zariski's Main Theorem). It is then an isomorphism because
`X` is smooth, hence normal, and the characteristic is zero.
