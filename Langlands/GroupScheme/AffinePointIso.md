# Isomorphisms of affine group schemes from their points on affine tests

Let `k` be a field and let `G` and `H` be group schemes over `Spec k` whose
underlying schemes are affine. For a commutative `k`-algebra `A` (an object
of `CommAlgCat k`), `G.affinePoints A` is the group of morphisms
`Spec A ⟶ G` over `Spec k`. A morphism `f : A ⟶ B` acts by
`G.affinePointMap f`, which precomposes with `Spec B ⟶ Spec A`.

The module proves the affine Yoneda principle for group schemes:

> `isoOfAffinePoints e he : G ≅ H`. Here
> `e A : G.affinePoints A ≃* H.affinePoints A` is a group isomorphism for every
> commutative `k`-algebra `A`, and `he` says the family is natural:
> `e B (G.affinePointMap f v) = H.affinePointMap f (e A v)`.

The isomorphism restricts to `e A` on affine points. The construction shows
this (`AffinePointIso.comp_schemeHom`), but the module does not state it as a
separate lemma about `isoOfAffinePoints`.

This is the Yoneda lemma restricted to affine test schemes. An affine
scheme over `k` is `Spec` of its coordinate ring, so its identity morphism
is one of its own affine points. A morphism out of it is therefore
determined by the image of that point.

## Construction

- `AffinePointIso.schemeHom φ : G.X ⟶ H.X` is
  `PointedCoordinateWeights.homOfAffinePoints` applied to a family `φ` of maps
  on affine points. It evaluates `φ` at the coordinate ring of `G`, on the
  point given by the coordinate isomorphism.
- `AffinePointIso.comp_schemeHom`: if `φ` is natural, composing an affine
  point `v` of `G` with `schemeHom φ` gives `φ A v`
  (`comp_homOfAffinePoints`).
- `AffinePointIso.mul_comp_schemeHom`: if each `φ A` is a homomorphism, then
  `schemeHom φ` is multiplicative on points over every `T` over `Spec k`.
  First it checks the universal pair `(fst, snd)` on `G × G`, with
  `affine_hom_ext` on the affine product. A general pair `(x, y)` factors
  through the universal pair by `lift x y`.
- `isoOfAffinePoints` builds `Φ = schemeHom e` and `Ψ = schemeHom e⁻¹`. The
  composites `Φ ≫ Ψ` and `Ψ ≫ Φ` agree with the identity on affine points, so
  they are identities by `affine_hom_ext`. Composition with `Φ` is then a
  natural family of group isomorphisms on points over every `T`, and
  `GroupScheme.isoOfPoints` turns it into an isomorphism of group schemes.
