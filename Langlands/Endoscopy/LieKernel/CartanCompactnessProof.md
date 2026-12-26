# Harish-Chandra's compactness lemma on regular Cartan subalgebras

This module proves `Langlands.Endoscopy.LieKernel.CartanCompactnessStatement`
(`Langlands/Endoscopy/LieKernel/CartanCompactness.lean`) as the theorem
`Langlands.Endoscopy.LieKernel.CartanCompact.cartanCompactness`. The second conjunct,
properness of orbits on the Cartan subalgebra, is
`CartanProper.cartanProperness` (`CartanProper.lean`). This module proves the first
conjunct, `CompactnessLemmaStatement`, as `compactnessLemma`.

Notation: `F` is a nonarchimedean local field of characteristic zero, `G` a connected
reductive group over `F`, and `𝔤 = Space G` its rational Lie algebra. The rational
points `G(F)` act on `𝔤` by the adjoint action `g • w`. `x` is a regular point,
`𝔱 = Cartan G x = ker(ad x)` and `T = torus G x` is the stabilizer of `x` in `G(F)`.
Put `r = dim 𝔱`.

The literature proofs (Harish-Chandra, LNM 162, Part VI, §1, Lemma 25; Kottwitz, Clay
Math. Proc. 4, Lemma 15.1) are cited in `CartanCompactness.md`. The Lean proof below
uses a different route. It needs only the local submersion of the conjugation map at
a point and the finiteness of the Weyl group of `T`.

## Linear algebra of the Fitting decomposition (section `Fitting`)

These results hold for a finite-dimensional Lie algebra `L` over a field `K`. Fix
`z ∈ L`.

- `fittingZero K z` is the generalized kernel of `ad z`, which is the Engel
  subalgebra of `z`. `fittingOne K z = ⨅ₙ range((ad z)ⁿ)`. The two are complementary
  (`isCompl_fitting`, from `LinearMap.isCompl_iSup_ker_pow_iInf_range_pow`).
  Hence `fittingZero K z ⊔ range(ad z) = ⊤` (`sup_range_eq_top`). The dimension of
  `fittingZero K z` is the trailing degree of the characteristic polynomial of
  `ad z` (`finrank_fittingZero`).
- `fittingDet K z s` is the determinant of `ad s` compressed to `fittingOne K z`,
  that is `π ∘ ad s ∘ ι`, where `ι` is the inclusion and `π` the projection along
  `fittingZero K z`. It is nonzero at `s = z` (`fittingDet_self_ne_zero`), because
  `ad z` preserves `fittingOne K z` and has no kernel there.
- `mem_fittingZero_of_lie_eq_zero`: if `s ∈ fittingZero K z` and
  `fittingDet K z s ≠ 0`, then every `u` with `⁅s, u⁆ = 0` lies in `fittingZero K z`.
  *Proof.* Write `u = a + w` with `a ∈ fittingZero K z` and `w ∈ fittingOne K z`. The
  Engel subalgebra is closed under the bracket, so `⁅s, w⁆ = -⁅s, a⁆` lies in
  `fittingZero K z`. Hence the compression sends `w` to `0`. Injectivity of the
  compression gives `w = 0`.
- `charpoly_ad_lieEquiv`: Lie algebra automorphisms preserve the characteristic
  polynomial of `ad`. `symm_mem_of_mapsTo`: if a linear automorphism `f` maps a
  subspace `T` into a subspace `V` of the same dimension, then `f⁻¹` maps `V` into
  `T`.
- Over a topological field, with `L` carrying its module topology, `fittingDet K z`
  and every coefficient of the characteristic polynomial of `ad w` are continuous
  in their argument (`continuous_fittingDet`, `continuous_charpoly_coeff`). In
  matrix coordinates both are polynomial in the entries.

## Facts on `𝔤` (section `Group`)

- `charpoly_ad_smul`: `charpoly(ad(g • w)) = charpoly(ad w)`. Conjugation by `g` is a
  Lie algebra automorphism (`RationalLie.conjugation`).
- `fittingZero_eq_cartan`: for regular `x`, the generalized kernel of `ad x` is
  `𝔱`. The kernel of `ad x` meets its range only in `0`
  (`OrbitMeasuresProof.cartan_disjoint_range`), so `(ad x)ⁿ y = 0` forces
  `ad x y = 0` by induction on `n`.
- `coeff_ne_zero`: the coefficient of `X^r` of `charpoly(ad x)` is nonzero. By the
  previous item and `finrank_fittingZero`, the trailing degree of this polynomial
  is `r`.
- `natTrailingDegree_eq`: if `v ∈ 𝔱` and the coefficient of `X^r` of
  `charpoly(ad v)` is nonzero, then the trailing degree of `charpoly(ad v)` is
  exactly `r`. It is at most `r`. It is at least `r` because `𝔱` is abelian
  (`CartanToral.lie_eq_zero`), so `𝔱 ⊆ ker(ad v) ⊆ fittingZero F v`.
- `continuous_coeff`, `continuous_fittingDet'`: the continuity statements above for
  `L = 𝔤`, whose topology is its module topology.
- `smul_mem_fittingZero`: let `v ∈ 𝔱`, `s ∈ fittingZero F z` with
  `fittingDet F z s ≠ 0`, and `k • v = s`. Then `k • 𝔱 ⊆ fittingZero F z`. Indeed, for
  `u ∈ 𝔱` we have `⁅v, u⁆ = 0`, so `⁅s, k • u⁆ = k • ⁅v, u⁆ = 0`. Then apply
  `mem_fittingZero_of_lie_eq_zero`.
- `inv_mul_mem_normalizer`: if `k₀` and `k` both map `𝔱` into a subspace `V` with
  `dim V = r`, then `k₀⁻¹ k` normalizes `T`. Since `x ∈ 𝔱`, `symm_mem_of_mapsTo` puts
  `(k₀⁻¹ k) • x` and `(k₀⁻¹ k)⁻¹ • x` in `𝔱`. Then apply `CartanToral.mem_normalizer`.

## The local statement (`exists_local`)

Let `Ω ⊆ 𝔱` be compact, with the coefficient of `X^r` of `charpoly(ad v)` nonzero for
every `v ∈ Ω`. Then every `z ∈ 𝔤` has a neighbourhood `N` and a compact set
`C ⊆ G(F)` with the following property: if `v ∈ Ω`, `g ∈ G(F)` and `g • v ∈ N`, then
`g = c t` with `c ∈ C` and `t ∈ T`.

*Proof.* Let `Φ : 𝔤 → F^(r+1)` send `w` to the coefficients of `X^0, …, X^r` of
`charpoly(ad w)`. `Φ` is continuous and `G(F)`-invariant. `Φ(Ω)` is compact, hence
closed.

1. If `Φ(z) ∉ Φ(Ω)`, take `N = Φ⁻¹(F^(r+1) ∖ Φ(Ω))` and `C = ∅`. By invariance no
   `g • v` with `v ∈ Ω` lies in `N`.
2. Otherwise `Φ(z) = Φ(v₀)` for some `v₀ ∈ Ω`. By `natTrailingDegree_eq` the
   characteristic polynomial of `ad v₀` has trailing degree `r`. It agrees with that
   of `ad z` in the coefficients of `X^0, …, X^r`, so `charpoly(ad z)` also has
   trailing degree `r`. Put `V = fittingZero F z`, so `dim V = r`, and
   `M = {s : fittingDet F z s ≠ 0}`, an open neighbourhood of `z`. Choose a compact
   neighbourhood `P` of `1` in `G(F)` (`rationalPoint_locallyCompactSpace`). The
   group `G` is smooth and `V ⊔ range(ad z) = ⊤`. By
   `RationalLie.adjointSlice_nhds_one` (`Weighted/AdjointSliceNearOne.lean`), the
   set `N = {h • s : h ∈ P, s ∈ V ∩ M}` is a neighbourhood of `z`.
3. Let `g • v = h • s ∈ N` with `v ∈ Ω`, `h ∈ P` and `s ∈ V ∩ M`. By
   `smul_mem_fittingZero` applied with `k = h⁻¹ g`, `h⁻¹ g` maps `𝔱` into `V`. If no
   rational point maps `𝔱` into `V`, then no such `g` exists and `C = ∅` works.
   Otherwise fix one such point `k₀`. By `inv_mul_mem_normalizer`, `k₀⁻¹ h⁻¹ g` lies
   in the normalizer of `T`. Take the finite set `E` of `CartanToral.exists_finset`.
   Then `e⁻¹ k₀⁻¹ h⁻¹ g ∈ T` for some `e ∈ E`, so
   `g = (h k₀ e) · (e⁻¹ k₀⁻¹ h⁻¹ g)` with `h k₀ e` in the compact set
   `C = ⋃_{e ∈ E} P k₀ e`.

## The compactness lemma (`compactnessLemma`)

The set `O` of `w ∈ 𝔤` where the coefficient of `X^r` of `charpoly(ad w)` is nonzero
is open and contains `x` (`coeff_ne_zero`). `𝔤` is locally compact
(`CartanExponentialProof.lie_top`), so there is a compact neighbourhood `U ⊆ O` of
`x`. This `U` is the neighbourhood of the statement. Let `K ⊆ 𝔤` be compact. The set
`Ω = U ∩ 𝔱` is compact, because `𝔱` is closed (`CartanExponentialProof.cartan_closed`),
and it satisfies the hypothesis of `exists_local`. Cover `K` by the neighbourhoods
`N(z)`, `z ∈ K`, and extract a finite subcover `N(z₁), …, N(zₘ)`. Take
`C = C(z₁) ∪ … ∪ C(zₘ)`. If `v ∈ 𝔱 ∩ U` and `g • v ∈ K`, then `g • v ∈ N(zᵢ)` for some
`i`, so `g = c t` with `c ∈ C(zᵢ) ⊆ C` and `t ∈ T`.

## Declarations

- Section `Fitting`: `fittingZero`, `fittingOne`, `isCompl_fitting`,
  `sup_range_eq_top`, `finrank_fittingZero`, `fittingProj`, `fittingDet`,
  `fittingDet_self_ne_zero`, `mem_fittingZero_of_lie_eq_zero`,
  `charpoly_ad_lieEquiv`, `symm_mem_of_mapsTo`, `continuous_fittingDet`,
  `continuous_charpoly_coeff`, and the smaller lemmas `mem_fittingZero_iff`,
  `self_mem_fittingZero`, `lie_mem_fittingZero`, `lie_mem_fittingOne`,
  `fittingOne_le_range`.
- Section `Group`: `charpoly_ad_smul`, `fittingZero_eq_cartan`, `coeff_ne_zero`,
  `natTrailingDegree_eq`, `continuous_coeff`, `continuous_fittingDet'`,
  `smul_mem_fittingZero`, `inv_mul_mem_normalizer`, `exists_local`.
- `compactnessLemma : CompactnessLemmaStatement`,
  `cartanCompactness : CartanCompactnessStatement`.
