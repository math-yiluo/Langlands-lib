# Twisting by a projective Galois cocycle over a finite Galois extension

Let `L/k` be a finite Galois extension, `G` an affine group scheme over `k`, and
`c : Gal(L/k) → G(L)` a map whose coboundary defect
`c(στ)⁻¹ · c(σ) · σ(c(τ))` is central. Then `G` has an inner twist `H` over `k`
on which the Galois action is the one of `G` twisted by conjugation by `c`. This
is the descent step that turns a cocycle *modulo the centre* (for instance a
rigid cocycle in the sense of Kaletha, *Rigid inner forms of real and p-adic
groups*, Ann. of Math. 184 (2016), §5.1) into an inner form, without passing
through the adjoint group. The module proves

```lean
theorem Langlands.GroupScheme.GaloisCocycle.exists_projectiveTwist
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [FiniteDimensional k L] [IsGalois k L]
    (c : (L ≃ₐ[k] L) → G.affinePoints (CommAlgCat.of k L))
    (hc : ∀ (σ τ : L ≃ₐ[k] L) {Z : Over (Spec (CommRingCat.of k))}
      (a : Z ⟶ cover k L) (g : Z ⟶ G.X),
      Commute (a ≫ ((c (σ * τ))⁻¹ * (c σ * GaloisPoint.conjugate k L G σ (c τ)))) g)
    (hG : IsAffineHom G.X.hom) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of k))) (e : LocalGroupIso G H (cover k L)),
      IsAffineHom H.X.hom ∧
        ∀ {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k L) (σ : L ≃ₐ[k] L)
          (g : Z ⟶ G.X),
          e.toFun (a ≫ arrow k L σ) g = e.toFun a ((a ≫ c σ) * g * (a ≫ c σ)⁻¹)
```

Here `cover k L` is the field cover `Spec L → Spec k` as an object over `Spec k`,
`arrow k L σ` is its automorphism induced by `σ`, and
`GaloisPoint.conjugate k L G σ` is the Galois action on `G(L)`. The hypothesis
`hc` is the centrality of the defect read scheme-theoretically: over every test
`Z` and every point `a` of the cover over `Z`, the defect pulled back along `a`
commutes with every point `g` of `G` over `Z`. The conclusion gives an affine
group scheme `H` over `k` and natural isomorphisms `e_a : G(Z) ≃* H(Z)` for the
points `a` of the cover (a `LocalGroupIso`), with the twisting law: moving the
coordinate `a` by `σ` changes `e` by the inner automorphism of `c σ`.

The module imports `Langlands.GroupScheme.Rational.FiniteGaloisTwistExistence`
(point-level Čech descent data and the published finite Galois effective
descent of affine group schemes) and `Langlands.GroupScheme.GaloisCocycleConstruction`
(the cover, its Galois arrows and their decomposition of the double overlap). It
sets `maxHeartbeats 800000` and the three `backward.*` transparency options used
by the Library's descent modules. The proof uses only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Route

1. The double overlap `Spec L ×_k Spec L` is the disjoint union of copies of
   `Spec L` indexed by `Gal(L/k)`; on the copy of `σ` the two projections are
   the identity and the arrow of `σ`. The values `c(σ)` glue to one morphism
   from the overlap to `G`. Pulling it back along the pair `(b, d)` of two
   points of the cover over a test `Z` gives a point `pairValue c b d` of `G`
   over `Z`, natural in `Z`, equal to `a ≫ c σ` when `(b, d) = (a, a ≫ arrow σ)`.
2. Conjugation by `(pairValue c b d)⁻¹` is a point-level overlap datum
   (`PointDescent.PointOverlap`). Writing `P = pairValue c b d`,
   `Q = pairValue c d e` and `R = pairValue c b e`, its cocycle law is
   `Q⁻¹ (P⁻¹ g P) Q = R⁻¹ g R`. This is checked on the Galois components:
   there the three values are `c σ`, `σ(c τ)` and `c(στ)`, and the two sides
   differ by conjugation by the defect, which is trivial by `hc`. This is an
   identity of *conjugations*: `c` itself need not be a cocycle.
3. The published `affineGroupSchemeFiniteGaloisObjectDescent` descends the
   resulting Čech datum on the base change of `G` to `Spec L` to an affine group
   scheme `H` over `k`. Its solution, read on points of the cover
   (`PointDescent.solutionLocalIso`), is `e`; `PointDescent.solutionLocalIso_overlap`
   at the pair `(a, a ≫ arrow σ)` is the twisting law.

## Declarations

All declarations are in the namespace `Langlands.GroupScheme.GaloisCocycle`.

The private helpers `overlap`, `pair`, `pair_comp`, `componentObjects`,
`componentMap` (an isomorphism from the coproduct of the Galois components onto the
double overlap), `i_comp_componentMap`, `pair_translated`, `overlapValue`,
`pair_value` and `hom_ext_of_translated_pair` repeat the private helpers of
`Langlands.GroupScheme.GaloisCocycleConstruction`, which are not accessible from
another module:

- `pair a b` is the point of the double overlap with coordinates `a` and `b`, and
  `pair_comp` is its naturality.
- `overlapValue c` is the morphism from the double overlap to `G` equal to `c σ`
  on the component of `σ`; `pair_value` evaluates it at `pair a (a ≫ arrow σ)`.
- `hom_ext_of_translated_pair b d` reduces an equality of two morphisms out of a
  test `Z` to the members of the open cover of `Z` on which `d` is `b` moved by
  some `σ` (`pair_translated` describes these members).

New declarations:

- `pairValue c a b := pair a b ≫ overlapValue c`, with naturality
  `comp_pairValue` and value `pairValue_translate : pairValue c a (a ≫ arrow σ) = a ≫ c σ`.
- `conj_cocycle_translated` proves the conjugation cocycle law on translated
  triples `(a, a ≫ arrow σ, a ≫ arrow σ ≫ arrow τ)` from `hc`, using
  `arrow_mul` and the fact that `(a ≫ arrow σ) ≫ c τ` is `a ≫ σ(c τ)`.
- `conj_cocycle` extends it to arbitrary triples `(b, d, e)` by two applications
  of `hom_ext_of_translated_pair`.
- `projectiveOverlap c hc : PointDescent.PointOverlap (Spec.map (CommRingCat.ofHom (algebraMap k L))) G`
  has `toFun b d = MulAut.conj (pairValue c b d)⁻¹`; its naturality is
  `comp_pairValue` and its cocycle law is `conj_cocycle`.
- `exists_projectiveTwist` is the main theorem, proved as in step 3 above.

## What is not proved

The module does not identify `H` up to isomorphism, does not show that `H`
depends only on the class of `c`, and does not treat infinite extensions; the
passage from a separable closure to a finite Galois subextension is done in
`Langlands.Endoscopy.Rigid.InnerTwistExistence`.
