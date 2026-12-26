# The adelic torus as the centralizer of a regular elliptic adelic point

The module `Langlands.Stabilization.Elliptic.RegularCentralizerTransport` works with an
inner identification `e : InnerIdentification J G` over a number field `F` and a stable
class `z : StrongClass F J`. Write `T` for the reference torus `z.rep.a.torus.toGrp`,
`B = F̄ ⊗_F 𝔸_F`, `extG` for `TensorGaloisPoint.extend F F̄ (Adeles F) G` (from `G(𝔸_F)`
to `G(B)`), and `D` for `geometricDiagonal F G (e.point z)`, the geometric
representative seen in `G(B)`.

Let `x` be a point of the adelic locus `adelicLocus F G (e.image z)` and `g ∈ G(B)` with
`g · extG x · g⁻¹ = D`. The module constructs an isomorphism of topological groups
`T(𝔸_F) ≃ₜ* Z_{G(𝔸_F)}(x)` that sends `t` to the adelic point whose extension is
`g⁻¹ · e.torusMap z t · g`. The isomorphism does not depend on `g`, and it is compatible
with conjugating `x`. This is the identification used in
`InnerIdentification.Carried` of `Langlands.Stabilization.Elliptic.RegularOrbitalData`.

## Setting

- `InnerIdentification.datum e z : RegularDatum F G` is the regular datum with reference
  group `J`, torus `z.rep.a`, element `z.rep.element`, the twisting `e.ψ`, and `G`
  itself (with the identity) as the group of discrepancies. `datum_geometricPoint`,
  `torusMap_eq` and `datum_derivedImage` identify its geometric point, its torus image
  and its derived image with `e.point z`, `e.torusMap z` and the identity. By
  `datum_isDiscrepancy`, every Galois element has a discrepancy, which comes from
  `e.inner`.
- `exists_conjugator`: every `x` in the adelic locus has a `g ∈ G(B)` with
  `g · extG x · g⁻¹ = D`. The locus is defined by conjugacy of the two images in
  `G(𝔸_F ⊗ F̄)`. The conjugating element is moved to `G(B)` by the commutativity
  isomorphism of the tensor product.

## Galois descent of the transport

Fix such `x` and `g`.

- `exists_conjugate_conjugator`: for each `σ ∈ Gal(F̄/F)`, the Galois conjugate of `g`
  is `U · τ(w) · g`. Here `U` is the image of a discrepancy `u` for `σ`, and `τ(w)` is
  the torus image of some `w ∈ T(B)`. Indeed, `U⁻¹ · σ(g) · g⁻¹` commutes with `D`,
  because `σ(D) = U D U⁻¹`. So `RegularDatum.commute_geometricPoint_iff` (with
  `z.rep.centralizer`) puts it in the torus image.
- `conjugate_conj_torusImage`: since `G` is connected reductive, conjugating the torus
  image by `g⁻¹` commutes with Galois conjugation:
  `σ(g⁻¹ τ(s) g) = g⁻¹ τ(σ s) g`. The proof uses `RegularDatum.conjugate_torusImage` and
  the commutativity of the torus image (`RegularDatum.torusImage_commute`).
- `exists_transport`, `transportPoint`, `extend_transportPoint`: for
  `t ∈ T(𝔸_F)`, the point `g⁻¹ · e.torusMap z t · g` is Galois fixed. So it is the
  extension of a unique adelic point, by
  `TensorGaloisPoint.exists_extend_eq_of_isGalois`.
- `transportHom hG hg : T(𝔸_F) →* G(𝔸_F)` is the resulting homomorphism, with
  `extend_transportHom`. Multiplicativity follows from the injectivity of `extG`.
- `torusMap_commute`: the torus image commutes with `D`.
- `transportHom_mem`: the image lies in the centralizer
  `twistedCentralizer (MonoidHom.id _) x`.
- `transportHom_injective`: the map is injective, since `RegularDatum.torusImage_injective`
  holds and `extG` is injective on `T`.
- `transportHom_surjective`: every point `y` of the centralizer is in the image.
  `g · extG y · g⁻¹` commutes with `D`, so it equals `τ(w)` for some `w ∈ T(B)`. The
  element `w` is Galois fixed by `conjugate_conj_torusImage` and the injectivity of `τ`,
  so it is the extension of some `t ∈ T(𝔸_F)`.

## Continuity

The adelic topology on `G(𝔸_F)` is tested on coordinate functions
(`GroupScheme.continuous_affinePoints_iff`). The ring `B` carries no topology, so the
proof writes the coordinates of `transportHom` through a universal point.

- `coordinates_affineMap`: coordinates commute with extension of coefficients.
- `UniversalRing z = B ⊗_F Γ(T)`, `universalPoint z ∈ T(B ⊗ Γ(T))` (the point with
  coordinate map `b ↦ 1 ⊗ b`), and `specialize t : B ⊗ Γ(T) →ₐ B`, `b ⊗ h ↦ b · (1 ⊗ t(h))`.
  `specialize_comp_includeLeft` and `affineMap_universalPoint` show that specialization
  is the identity on `B` and sends the universal point to `extG t` for `T`.
- `universalStructure z` is the structure map of `Spec(B ⊗ Γ(T))` over `Spec F̄`.
  `universalTransport g` is the point
  `g⁻¹ · e.ψ(universal point in T) · g` of `G(B ⊗ Γ(T))`. By the naturality of `e.ψ`,
  `affineMap_universalTransport` shows that it specializes at `t` to
  `g⁻¹ · e.torusMap z t · g`.
- `exists_adelicRetraction`: there is an `F`-linear `Λ : B → 𝔸_F` with
  `Λ(1 ⊗ c) = c` and `Λ(b · (1 ⊗ c)) = Λ(b) · c`. It is `λ ⊗ id` for an `F`-linear
  functional `λ` on `F̄` with `λ(1) = 1`.
- `continuous_transportHom`: for each coordinate function `a` of `G`, applying `Λ` to the
  specialization of the corresponding coordinate `p` of `universalTransport g` gives the
  coordinate `a` of `transportHom hG hg t`. Writing `p` as a sum of pure tensors
  `b ⊗ h`, this is a finite sum of the functions `t ↦ Λ(b) · h(t)`. Each of these is
  continuous by `GroupScheme.continuous_affinePointEvaluation`.
- `centralizerEquiv hG hg : T(𝔸_F) ≃ₜ* twistedCentralizer (MonoidHom.id _) x` is the
  bijective continuous homomorphism onto the centralizer. Its inverse is continuous by
  the open mapping theorem `MonoidHom.isOpenMap_of_sigmaCompact`. The centralizer is
  closed (`isClosed_twistedCentralizer`), hence locally compact, and `T(𝔸_F)` is
  σ-compact. `centralizerEquiv_apply` gives its values. `conj_extend_centralizerEquiv`
  shows `g · extG (centralizerEquiv hG hg t) · g⁻¹ = e.torusMap z t`.

## Independence of the conjugator and conjugation

- `conj_torusMap_congr`: two conjugators `g, g'` of the same point `x` satisfy
  `g'⁻¹ · e.torusMap z t · g' = g⁻¹ · e.torusMap z t · g`. Indeed, `g' g⁻¹` commutes
  with `D`, so it lies in the commutative torus image.
- `transportHom_congr`, `centralizerEquiv_congr`: hence the transport and the
  identification do not depend on the conjugator.
- `conj_extend_twistedConj`: if `g` conjugates `x` to `D`, then `g · extG k` conjugates
  `twistedConj (MonoidHom.id _) k x = k⁻¹ x k` to `D`.
- `centralizerEquiv_twistedConj`: the identification at `k⁻¹ x k`, built from
  `g · extG k`, is the identification at `x` followed by
  `BaseChange.twistedCentralizerConj (MonoidHom.id _) x k` (conjugation by `k`).
