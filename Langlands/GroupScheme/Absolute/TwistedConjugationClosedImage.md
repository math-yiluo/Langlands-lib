# Twisted conjugation onto a Borel subgroup: dense range implies surjectivity on points

Module `Langlands.GroupScheme.Absolute.TwistedConjugationClosedImage`, namespace
`Langlands.GroupScheme.TwistedConjugation`.

## Source

R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968),
Lemma 7.3 and the first half of its proof (printed pp. 49–50). There `σ` is an endomorphism of a
connected linear algebraic group `G`, `B` is a `σ`-stable Borel subgroup, and Steinberg shows
that every element of `G` has the form `x b σ(x)⁻¹` with `x ∈ G`, `b ∈ B`. The proof has two
halves: the image of `(x, b) ↦ x b σ(x)⁻¹` is closed, and it is dense. This module formalizes
the first half in the form in which it is used: dense range implies that every rational point
is reached. It does not prove the density.

## Declarations

All objects live over `Spec k` for a field `k`; group schemes are
`GroupScheme (Spec (CommRingCat.of k))`, and rational points are morphisms from
`Over.mk (𝟙 (Spec (CommRingCat.of k)))`.

- `twistedConjugation i σ : H.X ⊗ B.X ⟶ H.X` — for a morphism of group schemes `i : B ⟶ H` and
  an endomorphism `σ : H ⟶ H`, the morphism `(x, b) ↦ x · i(b) · σ(x)⁻¹`, written with the
  group-object structure on `H.X` as `fst * (snd ≫ i) * (fst ≫ σ)⁻¹`.
- `lift_twistedConjugation` — on `T`-points, `lift x b ≫ twistedConjugation i σ` is
  `x * (b ≫ i) * (x ≫ σ)⁻¹`.

For a group scheme `G`, a `k`-scheme `Q` and any morphism `φ : G.X ⊗ Q ⟶ Q` (no action axioms
are needed):

- `incidence φ` — the set of points of `G × Q` lying over the diagonal of `Q` under
  `(g, y) ↦ (φ(g, y), y)`, the point-set form of `{(g, y) | φ(g, y) = y}`.
- `fixingLocus φ` — the image of `incidence φ` under the first projection to `G`.
- `isClosed_incidence` — `incidence φ` is closed when `Q` is separated (the diagonal of a
  separated morphism is a closed immersion).
- `isClosed_fixingLocus` — `fixingLocus φ` is closed when `Q` is proper (the projection
  `G × Q ⟶ G` is the base change of `Q ⟶ Spec k`, hence universally closed).
- `mem_fixingLocus_of_eq` — if `g` and `y` are rational points with `φ(g, y) = y`, the point
  of `G` underlying `g` lies in `fixingLocus φ`.
- `exists_eq_of_mem_fixingLocus` — conversely, over an algebraically closed field, with `G` and
  `Q` locally of finite type and `Q` separated, a rational point `g` whose underlying point lies
  in `fixingLocus φ` admits a rational point `y` of `Q` with `φ(g, y) = y`.

These generalize the declarations `BorelPointContainment.incidence`,
`BorelPointContainment.fixingLocus` and their lemmas in
`Langlands.GroupScheme.Absolute.BorelPointContainmentDensity`, stated there for the action
morphism of a scheme action `a : SchemeAction G Q`, to an arbitrary morphism `φ`; the proofs
are the same.

- `exists_eq_of_denseRange` — **main result.** Let `k` be algebraically closed, `H` a group
  scheme over `k` that is smooth, affine and connected, `i : B ⟶ H` a Borel subgroup
  (`IsBorelSubgroup i`), and `σ : H ⟶ H` an endomorphism with `σ(B) ⊆ B`, given by
  `f : B ⟶ B` with `f ≫ i = i ≫ σ`. If `(twistedConjugation i σ).left` has dense range, then
  every rational point `g` of `H` equals `x * (b ≫ i) * (x ≫ σ)⁻¹` for some rational points `x`
  of `H` and `b` of `B`.

## Proof of `exists_eq_of_denseRange`

1. `smoothSubgroupQuotientExistence` gives the quotient `q : H.X ⟶ Q` by the Borel subgroup,
   separated, of finite type, with fibres the cosets of `B`; `isProper_of_borel_coset` shows
   that `Q` is proper over `k`.
2. Since `σ` maps `B` into itself, `σ ≫ q` is constant on cosets, so
   `ParabolicQuotient.exists_factor` gives `σ̄ : Q ⟶ Q` with `q ≫ σ̄ = σ ≫ q`.
3. With the left action `a = Dynamic.flagQuotientSchemeAction` of `H` on `Q`, set
   `φ(y, z) = y · σ̄(z)`. On points, `φ(y, q(x)) = q(y · σ(x))`.
4. For every closed point of `H × B`, given by a rational point `(x, b)`, the image
   `g = x · i(b) · σ(x)⁻¹` satisfies `φ(g, q(x)) = q(g · σ(x)) = q(x · i(b)) = q(x)`, so
   `mem_fixingLocus_of_eq` puts it in the fixing locus. As `H × B` is locally of finite type
   over `k`, hence Jacobson, its closed points are dense, and the preimage of the closed set
   `fixingLocus φ` is all of `H × B`. So the range of twisted conjugation lies in
   `fixingLocus φ`, and by density and `isClosed_fixingLocus` the fixing locus is all of `H`.
5. For a rational point `g`, `exists_eq_of_mem_fixingLocus` gives a rational point `y` of `Q`
   with `φ(g, y) = y`. Lifting `y` along the surjective `q`
   (`Langlands.exists_point_lift_of_locallyOfFiniteType_surjective`) to a rational point `x` of
   `H` gives `q(g · σ(x)) = q(x)`, so `g · σ(x) = x · i(b)` for a rational point `b` of `B`, that
   is `g = x · i(b) · σ(x)⁻¹`.

Steinberg phrases step 4 as the closedness of the image of `(x, b) ↦ x b σ(x)⁻¹`: the image is
the set of `g` fixing some point of the flag variety under `z ↦ g · σ̄(z)`, which is closed by
properness. The formalization works with the closed set `fixingLocus φ` directly and only
recovers the twisted conjugates at rational points.
