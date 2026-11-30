# Proof that an irreducible summand of `L²([G])` is isotypic at the archimedean place

Module `Langlands.Global.CompactQuotientArchimedeanIsotypicProof`, namespace
`Langlands.Global.RestrictionSplitCentre`. The theorem `compactQuotientArchimedeanIsotypic`
proves `CompactQuotientArchimedeanIsotypicStatement` (module
`Langlands.Global.CompactQuotientArchimedeanIsotypicStatement`). That proposition says: if
`T₀` is an irreducible closed `G(𝔸_F)`-invariant subspace of `L²([G])`, then any two
irreducible closed `G(F_∞)`-invariant subspaces `W₁`, `W₂` of `T₀` are related by a linear
isometric equivalence `u : W₁ ≃ₗᵢ[ℂ] W₂` intertwining the right translations by `G(F_∞)`.

## Notation

`R = canonicalL2RightAction F G centralSplitTorusCharacter hG` is the right regular
representation of `G(𝔸_F) = AdelicGroupPoints F G` on `L²([G]) = Lp ℂ 2 (canonicalMeasure F G)`.
`AdelicGroupPoints.ofInfinite F G : G(F_∞) → G(𝔸_F)` and
`AdelicGroupPoints.ofFinite F G : G(𝔸_{F,f}) → G(𝔸_F)` are the inclusions with finite,
respectively archimedean, component `1` (module `Langlands.Global.AdelicGroupProduct`).

## The auxiliary lemma

`exists_ofInfinite_mul_ofFinite F G g`: every adelic point `g` is
`ofInfinite h * ofFinite k` for some `h ∈ G(F_∞)` and `k ∈ G(𝔸_{F,f})`. Take `h` and `k` to be
the archimedean and finite components `infinite F G g` and `finite F G g`. By
`ofInfinite_eq_pair`, `ofFinite_eq_pair` and `pair_mul`, the product is
`pair (infinite g) (finite g)`, which is `g` by `pair_projections`.

## The proof

The proof applies `Langlands.Analysis.exists_linearIsometryEquiv_of_le_of_commute` (module
`Langlands.Representation.Unitary.IrreducibleIntertwining`). That lemma concerns a
representation `ρ` of a group by norm-preserving operators on a Hilbert space, an irreducible
subrepresentation `V` of `ρ`, and homomorphisms `ι : H →* G`, `κ : K →* G` with commuting images
such that every element of `G` is a product `ι h * κ k`. It asserts that any two irreducible
subrepresentations of `ρ ∘ ι` contained in `V` are related by a linear isometric equivalence
intertwining the actions of `H`. The theorem instantiates it with

* `ρ = R`, which preserves norms by `norm_canonicalL2RightAction` (module
  `Langlands.Global.AdelicGroupDiscreteSpectrumReduction`), and `V = T₀`;
* `ι = ofInfinite F G` and `κ = ofFinite F G`. The images commute by `factors_commute`
  (module `Langlands.Global.AdelicGroupProduct`), and they generate `G(𝔸_F)` by
  `exists_ofInfinite_mul_ofFinite`;
* the subspaces `W₁`, `W₂ ≤ T₀` and their irreducibility under `R ∘ ofInfinite`, which are
  hypotheses of the statement.

The intertwining condition of the lemma, `u y = (ρ ∘ ι) g (u x)` whenever
`y = (ρ ∘ ι) g x`, is the one of the statement, since `(ρ ∘ ι) g = R (ofInfinite g)`.

The lemma's own proof uses no tensor product decomposition. Let `y₀ ≠ 0` be a vector of `W₂`.
The closed span of the translates `R(ofFinite k) W₁` is invariant under `G(𝔸_F)`: the
translations by `G(F_∞)` preserve `W₁` and commute with those by `G(𝔸_{F,f})`, and every adelic
point is a product of the two kinds. It is nonzero and contained in `T₀`, so it equals `T₀`,
which contains `y₀`. Hence `⟪R(ofFinite k) x₀, y₀⟫ ≠ 0` for some `k` and some `x₀ ∈ W₁`;
otherwise `y₀` would be orthogonal to `T₀`. The operator `B = R(ofFinite k)` commutes with the action of `G(F_∞)`. The
compression of `B` from `W₁` to `W₂` is a nonzero intertwining operator. By Schur's lemma it is a
positive multiple of an isometry, whose image is a nonzero closed invariant subspace of `W₂`,
hence all of `W₂`. This is the module's `exists_linearIsometryEquiv_of_inner_ne_zero`.

## Comparison with the argument of the statement page

The page of `CompactQuotientArchimedeanIsotypicStatement` derives the result from the
factorization `T₀ ≅ π_∞ ⊗̂ π^∞` of an irreducible unitary representation of
`G(F_∞) × G(𝔸_{F,f})` (Getz–Hahn, Theorem 6.6.1, which uses the type I property of `G(F_∞)`)
and the commutant theorem of Folland (Theorem 7.11). The implemented proof avoids the
factorization: it uses only that the translations by `G(F_∞)` and by `G(𝔸_{F,f})` commute and
together generate `G(𝔸_F)`, together with Schur's lemma for an irreducible unitary
representation (the Library's `Langlands.Archimedean.exists_eq_scalar_of_unitary_commute`,
module `Langlands.Representation.Archimedean.UnitaryCommutant`, used by the lemma above). It
does not use the compactness hypothesis `CompactSpace (CanonicalQuotient F G)`, in agreement
with the remark on the statement page that the argument does not need it.
