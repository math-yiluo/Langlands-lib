# Transport of `Δ_I Δ_III₁` along a transport of admissible choices: proof

Module `Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof`.

`Langlands.Endoscopy.TransferFactor.Weil.deltaIDeltaIIIOneTransport` proves
`Weil.DeltaIDeltaIIIOneTransportStatement.{u}` (module
`Langlands.Endoscopy.TransferFactor.WeilTransportConditionalStatements`). Take a quasi-split `G`,
data satisfying `Weil.IsQuasiSplitTransferData`, admissible choices `c`, `c'` for `(γ_H, γ_G)`
whose tori `T`, `T'` contain the centralizers of `γ_T` and `γ_{T'}` (`CentralizerLeTorus`), and
isomorphisms `φ : T ≅ T'`, `φ_sc : T_sc ≅ T'_sc`, `ψ` satisfying `IsChoiceTransport` for
`h, h' ∈ G_sc(K)`. Carry the `a`-data of `c` to `T'` by `α' ↦ a_{α' ∘ φ}` and `s_T` to
`s_T ∘ φ⁻¹`. Then every product `v₁ v₃` of a value `v₁` of `Δ_I` and a value `v₃` of `Δ_III₁` for
`c` is such a product `v₁' v₃'` for `T'`, these `a`-data and this `s_T`. This is the content of
Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), Lemmas 3.2.B
and 3.4.A, as used in the proof of Theorem 3.7.A.

## Mathematical route

Write `ι : T_sc(K) → G_sc(K)` and `ι'` for `T'_sc`. `IsChoiceTransport` says that `φ` and `φ_sc` are
on `K`-points the conjugation by `y = h' h⁻¹`, and that `h`, `h'` conjugate `γ_G` to `γ_T` and
`γ_{T'}`.

1. **Roots and `a`-data.** Over `K`, `Int(y) ∘ i = i' ∘ φ`. So `α'` is a root of `T'` exactly when
   `α' ∘ φ` is a root of `T`, and `α' ↦ a_{α' ∘ φ}` are `a`-data for `T'`.
2. **The torus maps.** Over `K`, `φ ∘ (T_sc → T) = (T'_sc → T') ∘ φ_sc`, since both are the
   conjugation by `y` on `K`-points and these group schemes are smooth over the separably closed
   field `K`. Hence `α ↦ aSc(α ∘ φ_sc)` is the transport of the `a`-data to `T'_sc`, and the
   fixed restriction `κ` of `s_T` to `X_*(T_sc)` and the fixed restriction `κ'` of `s_T ∘ φ⁻¹` to
   `X_*(T'_sc)` correspond under `φ_sc` (`IsDualPullback`).
3. **The conjugating element.** The value `v₃` comes with a cocycle `z₃(σ) = h₃ σ(h₃)⁻¹` for some
   `h₃` conjugating `γ_G` to `γ_T`. The field `deltaIIIOne` of `IsQuasiSplitChoice` for `c'` gives
   `z₂(σ) = h₂ σ(h₂)⁻¹` with `h₂` conjugating `γ_G` to `γ_{T'}`. Since the centralizers lie in the
   tori, `h₃ h⁻¹ = ι(r)` and `h₂ h'⁻¹ = ι'(s)` for points `r`, `s` of the tori. The tori are
   commutative, so `φ_sc` is also the conjugation by `x = h₂ h₃⁻¹`.
4. **Splitting invariants (Lemma 3.2.B).** Let `z` be a cocycle representing `λ(T_sc)`. Then
   `σ ↦ φ_sc(z(σ)) · φ_sc(z₃(σ))⁻¹ · z₂(σ)` has image `φ_sc(z(σ)) · x σ(x)⁻¹` in `G_sc(K)`. It is
   therefore a splitting cocycle for `T'_sc` with the transported `a`-data, for `x g` and
   `φ_sc ∘ e`, where `g ∈ G_sc(K)` and `e = Int(g)` are the element and the conjugating
   isomorphism that come with `z` (`IsSplittingCocycle`). So
   `λ(T'_sc) = φ_sc(λ(T_sc)) · φ_sc(inv)⁻¹ · inv'` in `H¹(F, T'_sc)`, where `inv = [z₃]` and
   `inv' = [z₂]`.
5. **Values (Lemma 3.4.A).** Local duality for tori makes the Tate–Nakayama pairing with `κ'` a
   homomorphism `χ : H¹(F, T'_sc) → ℂ^×`. Naturality of the pairing (`torusCupDescent`) gives
   `χ(φ_sc(λ(T_sc))) = v₁` and `χ(φ_sc(inv)) = v₃⁻¹`. With `v₁' = χ(λ(T'_sc))` and
   `v₃' = χ(inv')⁻¹`, `v₁' v₃' = v₁ · v₃ · χ(inv') · χ(inv')⁻¹ = v₁ v₃`.

## Lemmas, by section

- `PointExt`: `hom_ext_of_rationalPoints_sepClosed` (over a separably closed field, morphisms from a
  smooth scheme to a separated one agree when they agree on rational points) and
  `baseChange_hom_ext_of_basePoints` (its form for base changes of group schemes, through
  `basePoints`).
- `Values`: `exists_hom_hasTorusValue_iff` (the values `HasTorusValue κ` are those of a
  homomorphism `TorusH1 → ℂˣ`, from `torusDuality`) and `hasTorusValue_torusH1Map` (values are
  natural along `IsDualPullback`, from `torusCupDescent` and `existsUnique_hasTorusValue`).
- `TorusPart`: `cocharacterValue_comp_baseChange`, `affinePointsTarget_inv_hom`,
  `affinePointsTarget_injective`, and `splittingTorusPart_trans` (the element `x(σ_T)` of
  `splittingTorusPart` is carried by `φ` to the one for the transported `a`-data and `φ ∘ e`).
- `Tits`: `IsNormalizingPoint.conj_point`, `exists_isNormalizingPoint_of_isTitsElement` and
  `exists_inv_conj_of_isTitsElement` (Tits elements of the pinning normalize its torus).
- `SplittingTransport`: `basePoints_groupHom_comp`, `isConjugatingIso_trans` (if `φ` is the
  conjugation by `x` and `e = Int(h)`, then `φ ∘ e = Int(x h)`), and `isSplittingCocycle_transport`
  (the cocycle of LS (2.3) is carried along `φ` to `z''(σ) = φ(z(σ)) · x σ(x)⁻¹`, for the
  transported `a`-data, `x h` and `φ ∘ e`).
- `Choices`: `isAffineHom_of_isMaximalTorus`, `smooth_baseChange_of_isTorus`,
  `torusPoints_injective`, `torusPoints_scToTorus`, `affinePointsTarget_comp`, and step 2 as
  `baseChange_scToTorus_transport` and `baseChange_scToTorus_transport_inv`.
- `Roots`: `baseChange_comp_innerIso` (`Int(x) ∘ i = i' ∘ φ` over `K`),
  `mem_rootFinset_transport_iff` (step 1, from `roots_mem_of_transport_iff` and
  `roots_image_of_transport` of `Langlands.GroupScheme.Rational.CrossTorusLieTransport`; the finite
  and infinite cases of `rootFinset` are treated separately) and `isADatum_transport`.
- `Cocycles`: `exists_isDualPullback`, `affinePointsTarget_smul`, local constancy of products,
  inverses and images of cocycles, the classes of products and inverses
  (`lcClass_mulCocycle_eq`, `lcClass_invCocycle_eq`), `torusH1Map_lcClass_eq_mapCocycle`, and
  `exists_scTorusPoints_eq_mul_inv` (two elements conjugating `γ_G` to `γ_T` differ by a point of
  `T_sc(K)` when `CentralizerLeTorus` holds; from `exists_scTorusPoints_eq`).
- `Transport`: `transport_cocycle_value` and `isSplittingInvariant_transport` (step 4),
  `exists_fixedDual_transport` (`κ'` and its correspondence with `κ`), `scTorusPoints_conj_eq`
  and `scTorus_transport_conj` (step 3), and `deltaIDeltaIIIOne_transport`, the result for a
  maximal torus `i : T → G` and `i' : T' → G` with hypotheses in the form of the fields of
  `IsChoiceTransport` (step 5).

`Weil.deltaIDeltaIIIOneTransport` applies `deltaIDeltaIIIOne_transport` to `c.inclusion`,
`c'.inclusion`, the fields `conj`, `conj'`, `torus` and `scTorus` of `IsChoiceTransport`, and the
invariant class given by the field `deltaIIIOne` of `IsQuasiSplitChoice` for `c'`. The hypotheses
`IsStronglyRegularPoint`, `CentralizerLeImage`, `Weil.IsQuasiSplitTransferData`, the choice
condition for `c` and the isomorphism `ψ` are not used.
