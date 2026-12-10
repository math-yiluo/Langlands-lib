# Existence of Iwasawa coordinates

Module `Langlands.Representation.RealReductive.IwasawaCoordinatesExist`.

The structure `RealReductiveGroup.IwasawaCoordinates` (module `SphericalFunction`) records a
maximal abelian subspace `𝔞` of `𝔭`, an element `H ∈ 𝔞` whose centralizer in `𝔤` is the
centralizer of `𝔞` (`IsRestrictedRegular`), and a homeomorphism `𝔞 × 𝔫 × K ≃ G` agreeing
with the Iwasawa map. The spherical function `Ξ`, the Schwartz seminorms and the statements
that use them quantify over such coordinates. This module proves that they exist for every
real reductive group, `RealReductiveGroup.nonempty_iwasawaCoordinates`.

## Results

- `exists_ker_add_smul_le_inf`. Let `A` and `B` be commuting symmetric operators on a
  finite-dimensional real inner product space. Then there is `t ≠ 0` with
  `ker (A + t B) ≤ ker A ⊓ ker B`.
- `exists_ker_le_of_isSymmetric_of_commute`. Let `φ : E →ₗ End V` be a linear family of
  pairwise commuting symmetric operators. Then some `φ e₀` has its kernel contained in the
  kernel of every `φ e`.
- `RealReductiveGroup.exists_isMaximalAbelianSubspace`. `𝔤` has a maximal abelian subspace
  of `𝔭`.
- `RealReductiveGroup.exists_isRestrictedRegular`. Every maximal abelian subspace `𝔞` of `𝔭`
  contains an `H` with `IsRestrictedRegular 𝔞 H`.
- `RealReductiveGroup.iwasawaCoordinatesOf`. The Iwasawa coordinates built from such `𝔞`
  and `H`, with the homeomorphism of the theorem `iwasawaDecomposition`.
- `RealReductiveGroup.nonempty_iwasawaCoordinates`. `Nonempty R.IwasawaCoordinates`.

## Proofs

**`exists_ker_add_smul_le_inf`.** Let `W = (ker A)ᗮ`.
- `A` and `B` map `W` into itself. For `u ∈ ker A`, `⟪u, A w⟫ = ⟪A u, w⟫ = 0`, and
  `⟪u, B w⟫ = ⟪B u, w⟫ = 0`, because `B u ∈ ker A` (`A` and `B` commute).
- `A` is injective on `W`. By `LinearMap.exists_antilipschitzWith` there is `K` with
  `‖w‖ ≤ K ‖A w‖` on `W`.
- With `b` the operator norm of `B` and `t = 1/(2(Kb + 1))`, the operator `A + t B` is
  injective on `W`: `‖w‖ ≤ K t b ‖w‖ ≤ ‖w‖/2`.
- Write `v ∈ ker (A + t B)` as `v₀ + w` with `v₀ ∈ ker A` and `w ∈ W`. Then
  `t B v₀ ∈ ker A` and `(A + t B) w ∈ W` add up to `0`, so both vanish. This gives `w = 0`
  and `B v₀ = 0`.

**`exists_ker_le_of_isSymmetric_of_commute`.** Choose `e₀` whose kernel has least dimension
(`Nat.find`). For any `e`, take `t` as above for `A = φ e₀` and `B = φ e`. Then
`dim ker φ(e₀ + t e) ≤ dim (ker A ⊓ ker B) ≤ dim ker A`. Minimality gives equality, so
`ker A ⊓ ker B = ker A` by `Submodule.eq_of_le_of_finrank_eq`, that is, `ker A ≤ ker B`.

**`exists_isMaximalAbelianSubspace`.** Lie subalgebras of the finite-dimensional `𝔤` satisfy
the ascending chain condition (`LieSubalgebra.wellFoundedGT_of_noetherian`). So the nonempty
family of abelian subalgebras contained in `𝔭` (it contains `⊥`) has a maximal member.

**`exists_isRestrictedRegular`.**
- Equip `𝔤` with the inner product `⟪X, Y⟫ = B(X, Y)` given by the trace form of the
  positive involution `R.dagger` (`involutionTraceForm`). The same inner product is used in
  `iSup_eigenspace_ad_eq_top` (module `IwasawaLieAlgebra`).
- For `X ∈ 𝔭`, `ad X` is symmetric (`involutionTraceForm_mul_left`, `_mul_right`).
- For `X, Y ∈ 𝔞`, `ad X` and `ad Y` commute, by the Leibniz rule and `⁅X, Y⁆ = 0`.
- The previous lemma, applied to `ad` restricted to `𝔞`, gives `H ∈ 𝔞` with
  `ker ad H ≤ ker ad X` for all `X ∈ 𝔞`. That is the nontrivial direction of
  `IsRestrictedRegular`; the other direction takes `X = H`.

**`iwasawaCoordinatesOf`, `nonempty_iwasawaCoordinates`.** The homeomorphism is the one given
by the first conjunct of `iwasawaDecomposition` (module `IwasawaDecompositionProof`).

## Sources

The results are standard facts about maximal abelian subspaces of `𝔭`. The proof here is
self-contained: the elementary linear-algebra argument above, with no classification of
restricted roots. The homeomorphism comes from the Library's theorem `iwasawaDecomposition`.
