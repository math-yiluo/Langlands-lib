# Weight-fibre sums at a wall cocharacter are orthogonal to the wall direction

Module `Langlands.Endoscopy.Weighted.CentralizerSideFibre`.

## Setting

Let `G` be a connected reductive group over a field `F`, and let `i : A₀ → G` be a split torus
with a root realization `Rr : RootRealization i R`. It identifies `ℝ ⊗ X_*(A₀)` with the
subspace `Rr.space` of the Euclidean space `E`, and `Rr.vector ν` is the vector of a cocharacter
`ν`. The realization realizes the reflections in the roots of `Rr.space` by rational points of
the normalizer of `A₀` (`Rr.RealizesReflections`). Let `f : A → A₀` be a subtorus whose space
`𝔞 = Rr.subtorusSpace f` is a Levi space of `R` (`IsLeviSpace`). Let `S, S'` be chambers of `𝔞`
(elements of `parabolics R 𝔞`), adjacent along `v ∈ 𝔞` (`IsAdjacentAlong`).

## Main statement

`RootRealization.inner_eq_zero_of_wall`. Let `q` be a cocharacter of `A` whose vector
`Rr.vector (q ≫ f)` is orthogonal to `v`, and let `β` be a character of `G_m`. Let `d ∈ Rr.space`
compute, by the inner product with the cocharacter vectors, the character

`∑_{α : (q ≫ f) ≫ α = β} (dim 𝔤_α) · α`

of `A₀`, the sum of the weights of `A₀` on `Lie G` that restrict to `β` along `q ≫ f`, each
counted with the dimension of its weight space. Then `⟪d, v⟫ = 0`.

The hypothesis `S ∈ parabolics R 𝔞` is needed: it makes the root `α₀` with restriction `v`
a root of `R`. Without it the conclusion fails. For example, take `GL₃` with its diagonal
torus, `𝔞 = E`, `q = e₁` and `β = 1`, so that `d = 2e₁ - e₂ - e₃`. The sets `{e₂}` and `{-e₂}`
are adjacent along `e₂` in the sense of `IsAdjacentAlong`, and `e₂` is orthogonal to `e₁`, but
`⟪d, e₂⟫ = -1`.

The character above is the restriction to `A₀` of the determinant of the centralizer
`Z = Z_G(q ∘ f)` acting on the `β`-weight space `𝔤_β` of `q ∘ f`. The product of these
characters over the weights `β` that are positive on the identity cocharacter of `G_m` is the
determinant of `Z` acting on the Lie algebra of the unipotent radical of the parabolic subgroup
of `q ∘ f`. This is the character used in the positivity argument for the negative Iwasawa
heights (Arthur 1976, Lemma 3.6; Waldspurger 2009, §4.3), for a cocharacter `q` in the common
wall of two adjacent chambers. The theorem says that each weight-fibre character is orthogonal
to the wall direction `v`.

## Proof

1. **The centralizer.** `G` is smooth, hence locally of finite presentation, so the dynamic
   centralizer of `μ = q ∘ f ∘ i` is represented by a closed subgroup `iZ : Z → G`
   (`dynamicBaseRepresentability`). `Z` is affine over the base because `iZ` is a closed
   immersion. The torus `A₀` centralizes its own cocharacter `μ`
   (`range_le_centralizer_groupHom_comp`), so `i` factors as `s : A₀ → Z`
   (`SubgroupFunctor.IsRepresentedBy.liftOfLE`). Then `q ∘ f ∘ s` is central in `Z`
   (`isCentral_comp_iff_le_dynamicCentralizer`).
2. **`d` computes a character of `Z`.** Let `ψ` be the weight-fibre character
   `weightFibreCharacter iZ (q ∘ f ∘ s) _ _ β` of `Z`. By `weightFibreCharacter_restrict`, applied
   to `A₀` through `s` and using `s ≫ iZ = i`, its restriction to `A₀` is the sum in the
   hypothesis on `d`. So `d` computes the restriction of the character `ψ` of `Z` to `A₀`.
3. **Roots orthogonal to the vector of `q ∘ f` are orthogonal to `d`.** Let `α ∈ R` with
   `⟪Rr.vector (q ≫ f), α⟫ = 0`. If `α` lies in `Rr.space`, then
   `RootRealization.inner_eq_zero_of_centralizerCharacter` gives `⟪d, α⟫ = 0`: the reflection
   in `α` is realized by a rational point of `Z`, and characters of `Z` are invariant under its
   inner automorphisms. Otherwise `α` is a padding root (`RootRealization.roots`), so it lies in
   `Rr.spaceᗮ` (`RootRealization.padSpan`), and `⟪d, α⟫ = 0` because `d ∈ Rr.space`.
4. **The root of the wall.** `v` is a simple root of `S`, hence the restriction
   `restrictedRoot 𝔞 α₀` of some `α₀ ∈ S ⊆ R`. The vector of `q ∘ f` lies in `𝔞` and
   `α₀ - v ∈ 𝔞ᗮ` (`Submodule.sub_starProjection_mem_orthogonal`). So
   `⟪Rr.vector (q ≫ f), α₀⟫ = ⟪Rr.vector (q ≫ f), v⟫ = 0`, and step 3 gives `⟪d, α₀⟫ = 0`.
5. **From `α₀` to `v`.** Every root of `R` vanishing on `𝔞` is orthogonal to the vector of
   `q ∘ f`, which lies in `𝔞`, so by step 3 it is orthogonal to `d`. Since `𝔞` is a Levi space,
   `inner_restrictedRoot_of_isLeviSpace` then gives `⟪d, v⟫ = ⟪d, restrictedRoot 𝔞 α₀⟫ = ⟪d, α₀⟫`,
   and this is `0` by step 4.
