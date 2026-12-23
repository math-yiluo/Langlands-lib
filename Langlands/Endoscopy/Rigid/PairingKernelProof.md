# Corollary 5.4 of Kaletha 2016: the kernels of the pairing of `H¹_ab` with `π₀(Z(Ĝ̄)⁺)`

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), Corollary 5.4 (printed p. 598), with `H¹_ab` as in
the errata (`kaletha-errata-addenda-2024`, §3), and the part of Proposition 5.3 (p. 597) that it
uses.

The theorem `Langlands.Endoscopy.Rigid.pairingKernel` proves the statement
`Langlands.Endoscopy.Rigid.PairingKernelStatement` of `Langlands.Endoscopy.Rigid.PairingStatement`.
Let `K` be a separable closure of `F`, `ι` a family of bijections
`Ȳ_{+,tor}(Z → G) → H¹_ab(u → W, Z → G)` with the properties `IsKalethaReductiveFamily` of
Theorem 4.11, and `[Z → G]` a valid object of `𝓡`. For the pairing
`⟨x, ṡ⟩ = ṡ(ι⁻¹(x))` (`reductivePairing`) of `H¹_ab(u → W, Z → G)` with the characters
`ṡ : π₁(Ḡ)/I π₁(G) → ℂˣ` (`ReductiveDualPlus`):

1. a class `x` with `⟨x, ṡ⟩ = 1` for every `ṡ` is the class of the trivial cocycle;
2. if `G` is a torus, or `F` carries the structure of a nonarchimedean local field, a character
   `ṡ` with `⟨x, ṡ⟩ = 1` for every `x` is trivial on the torsion of `π₁(Ḡ)/I π₁(G)`
   (`IsInIdentityComponent`).

Of the hypotheses of the statement, the proof uses only that each `ι X hX` is a bijection and
the field `natural` of `IsKalethaReductiveFamily`. The invariant `inv`, `IsLocalInvariant`,
`UExtension.IsCanonical`, the torus family `ιT` and the field `extends_torus` are not used. The
nonarchimedean case uses no hypothesis on the characteristic of `F`.

## Auxiliary declarations

In the namespace `Langlands.Endoscopy.Rigid.PairingKernel`:

- `expRat`, `expCircle`, `expCircle_injective`: the homomorphism `ℚ/ℤ → ℂˣ`, `r ↦ e^{2πir}`
  (written additively), and its injectivity, from `Complex.exp_eq_one_iff`.
- `eq_zero_of_forall_character`: an element of an abelian group `M` killed by every
  homomorphism `Multiplicative M →* ℂˣ` is `0`. Mathlib's
  `CharacterModule.eq_zero_of_character_apply` separates points by characters with values in
  `ℚ/ℤ`, and these are composed with `expCircle`.
- `iota_zero`: `ι X hX 0` is the class of `trivialRigidCocycle`. Choose a cocycle `x`
  representing `ι X hX 0` and apply `natural` to the zero endomorphisms `f = 0`, `f̄ = 0`,
  `g = 0` of `G`, `Ḡ`, `Z` (the zero morphisms of group schemes, which make the two squares
  commute) with `y = y' = 0` and `ȳ = 0`. It gives
  `ι X hX 0 = AbelianizedH1.mk (schemeMap 0 x)`, and the cocycle `schemeMap 0 x` is
  `w ↦ x(w) ≫ 0 = 1` (`MonObj.comp_one`), the trivial cocycle.
- `levelNorm ρ i`: for a representation `ρ` of `Gal(K/F)` on an abelian group and a level `i`
  with group `N = Gal(K/E)`, the endomorphism `N_{E/F} = Σ_{τ ∈ Γ/N} ρ(τ)` computed with the
  representatives `Quotient.out τ`; `levelNorm_apply` evaluates it.
- `levelNorm_invariant`: if `N` acts trivially, `N_{E/F}(ρ(σ) x) = N_{E/F}(x)`: right
  multiplication by the class of `σ` permutes `Γ/N`, and the representative of `τσ` differs
  from that of `τ` times `σ` by an element of `N`.
- `levelNorm_of_le`: for levels `i`, `j` with groups `N' ≤ N` and an element `m` fixed by `N`,
  `N_{E'/F}(m) = [N : N'] · N_{E/F}(m)` (`Subgroup.relIndex`). The proof writes
  `Γ/N' ≅ Γ/N × N/N'` (`Subgroup.quotientEquivProdOfLE`); the term of a class of `Γ/N'` only
  depends on its image in `Γ/N`, because `m` is fixed by `N`.
- `levelNorm_augmentation`: if `N` acts trivially on `π₁(Ḡ)`, `N_{E/F}` vanishes on
  `I π₁(G)` (`augmentationImageRed`), which is spanned by elements `ρ(σ) m − m`.
- `exists_trivial_level`: some level's group acts trivially on `π₁(Ḡ)`, namely the level
  `(N, 1)` for an open normal subgroup `N` splitting the chosen maximal torus of `Ḡ`
  (`KottwitzFields.exists_level`), since the Galois action on
  `π₁(Ḡ) = X_*(S̄)/X_*(S̄_sc)` is induced from that on `X_*(S̄)`.
- `torsion_le_of_step`: the torsion of `π₁(Ḡ)/I π₁(G)` lies in `Ȳ_{+,tor}` (`YbarPlusTorRed`)
  provided that for every level `i` acting trivially on `π₁(Ḡ)`, every `m ∈ π₁(Ḡ)` and every
  `n ≠ 0` with `n · N_i(m) = 0` satisfies `IsNormZero`. Indeed, if `n` kills the class of `m`,
  then `n m ∈ I π₁(G)`, so `n · N_i(m) = N_i(n m) = 0` for a level `i` from
  `exists_trivial_level`; then `IsNormZero m`, and the class of `m` lies in the span
  `Ȳ_{+,tor}`.
- `exists_openNormal_index` (for `F` a nonarchimedean local field): for every `n > 0`,
  `Gal(K/F)` has an open normal subgroup of index `n`, the kernel of the residue degree
  `Weil.Local.SepClosed.localResidueDegree F K : Gal(K/F) → Ẑ` followed by `Ẑ → ℤ/n`
  (`profiniteModProjection`), both surjective; this is the argument of
  `residueDegreeModKernel_index` in `Langlands.ClassFieldTheory.Local.UnramifiedExtensionDegreeProof`,
  for an arbitrary separable closure.
- `exists_refine_dvd`: every level `i` with group `N` has a refinement `j` with group
  `N' = N ∩ H ≤ N` such that `k` divides `[N : N']`, for `H` of index `k · [Γ : N]`: since
  `[Γ : H]` divides `[Γ : N'] = [N : N'] · [Γ : N]`.
- `isNormZero_of_local`: if `n ≠ 0` and `n · N_i(m) = 0`, refine `i` to `j` with `n ∣ [N : N']`;
  then `N_j(m) = [N : N'] · N_i(m) = 0` by `levelNorm_of_le`, and `j` acts trivially on `π₁(Ḡ)`.
- `isCommMonObj_Gbar`: if `G` is a torus, `Ḡ` is commutative. `G` is commutative
  (`IsTorus.isCommMonObj`), so `Ḡ(K)`, the image of `G(K)` under `q`
  (`ReductiveObject.IsValid.surjective`), is
  commutative. The base change `Ḡ_K` is smooth and affine over the separably closed field `K`,
  so `Ḡ_K × Ḡ_K` is smooth, hence reduced
  (`SmoothReducedProof.isReduced_of_smooth_over_field`) with dense `K`-points
  (`PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed`). The two morphisms
  `μ ∘ braiding` and `μ` agree on `K`-points, which correspond to pairs of points of `Ḡ(K)`
  (`GaloisPointComparison.baseChangeCoeffEquiv`), so they are equal
  (`PointTopology.hom_ext_of_denseRationalPoints`) and `Ḡ_K` is commutative; commutativity
  descends along the faithfully flat quasi-compact `Spec K → Spec F`
  (`isCommMonObj_of_baseChange`, `fieldExtension_fpqc`).
- `fundamentalGroup_eq_zero_of_smul`: if `G` is a torus, `π₁(Ḡ)` is torsion-free. The connected
  reductive commutative group `Ḡ` is solvable, hence a torus
  (`IsConnectedReductive.isTorus_of_isSolvableGroupScheme`); then
  `LocalDuality.torusToFundamental : X_*(Ḡ_K) → π₁(Ḡ)` is an additive bijection
  (`LocalDuality.torusFundamental`) and `X_*(Ḡ_K)` is torsion-free
  (`RationalCocharacterLift.torsionFree_cocharacterLattice`).
- `isNormZero_of_torus`: if `G` is a torus, `n ≠ 0` and `n · N_i(m) = 0`, then `N_i(m) = 0`.

## Proof

1. Suppose `⟨x, ṡ⟩ = ṡ(ι⁻¹(x)) = 1` for every character `ṡ`. By
   `eq_zero_of_forall_character`, `ι⁻¹(x) = 0`, so `x = ι(0)`, which is the trivial class by
   `iota_zero`.
2. In either case, `torsion_le_of_step` with `isNormZero_of_torus` or with
   `isNormZero_of_local` (after installing the local-field structure on `F` given by the
   hypothesis) shows that the torsion of `π₁(Ḡ)/I π₁(G)` lies in `Ȳ_{+,tor}`. Let `ṡ` pair
   trivially with every class and let `m` be torsion. Then `m ∈ Ȳ_{+,tor}` and
   `ṡ(m) = ṡ(ι⁻¹(ι(m))) = ⟨ι(m), ṡ⟩ = 1`.
