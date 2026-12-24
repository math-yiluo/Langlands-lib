# Langlands–Shelstad Theorem 3.7.A, transport of tori, Weil-type group: proof

Module `Langlands.Endoscopy.TransferFactor.WeilTorusTransportProof`.

This module proves `Weil.DeltaZeroTorusTransportReductionStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilTorusTransportStatements`) as
`Weil.deltaZeroTorusTransportReduction`. The hypothesis `Weil.EndoscopicRootCorrespondenceStatement`
says that `ℓ` carries the coroots of the pinning of `H` to coroots of the pinning of `G`, compatibly
with the roots. Under it, `Weil.DeltaZeroTorusTransportStatement` holds. The source is
Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), proof of
Theorem 3.7.A (pp. 28–29).

## Setting

The data satisfy `Weil.IsQuasiSplitTransferData`, `γ_G ∈ G(F)` is strongly regular, and `c`, `c'`
are admissible choices for `(γ_H, γ_G)` (`IsQuasiSplitChoice`). Their tori `T`, `T'` contain the
centralizers of `γ_T`, `γ_{T'}` in `G(K)` (`CentralizerLeTorus`), and their tori `T_H`, `T'_H`
contain the centralizer of `γ_H` in `H(K)` (`CentralizerLeImage`). Let `h, h' ∈ G_sc(K)` satisfy
`h γ_G h⁻¹ = γ_T` and `h' γ_G h'⁻¹ = γ_{T'}` in `G(K)`, and write `y`, `y'` for their images in
`G(K)`. The proof builds `φ : T ≅ T'`, `φ_sc : T_sc ≅ T'_sc` and `ψ : T_H ≅ T'_H` over `F` and
checks the conditions of `IsChoiceTransport`.

## The three isomorphisms

- `φ`: `exists_torusIso_of_centralizer` (module `TorusTransportFields`) with `y` and `y'`. On
  `K`-points it is conjugation by `y' y⁻¹`, the image of `h' h⁻¹`.
- `φ_sc`: `exists_scTorusIso_of_conj` with `x = h' h⁻¹`. Its hypotheses come from
  `exists_conj_eq_of_centralizer` and `conj_inv_conjugate_mem_range`.
- `ψ`: `exists_torusHIso_of_centralizer` with `δ_H` and `δ'_H`. This gives `i'_H ∘ ψ = i_H` and
  `ψ(δ_H) = δ'_H`. The tori `T_H` and `T'_H` are maximal by `conjugatingIsoMaximalTorus`,
  applied to the conjugating isomorphisms of the admissible embeddings.

The conditions `conj`, `conj'`, `torus`, `scTorus`, `inclusionH` and `point` of
`IsChoiceTransport` follow directly from these lemmas.

## The embedding condition `φ ∘ f = f' ∘ ψ`

The admissible embeddings `f : T_H → T` and `f' : T'_H → T'` come with conjugating isomorphisms
`e : T̄ ≅ T_K`, `e_H : T̄_H ≅ T_{H,K}` (and `e'`, `e'_H`) of the pinned tori. They satisfy
`y₀ ∘ e_H ∘ f_K = ℓ(y₀) ∘ e` for every cocharacter `y₀` of `T̄_H` (`IsAdmissibleEmbedding`).

1. Put `L = e_H ≫ f_K ≫ e⁻¹ : T̄_H → T̄`. Then `ℓ(y₀) = y₀ ≫ L` for every cocharacter `y₀`.
   The analogous `L'` built from `c'` has the same property. Hence `L = L'`, because the pinned
   torus `T̄_H` is split (`IsSplitTorus.hom_ext_of_cocharacters_over_field`).
2. The root correspondence hypothesis then gives, for every index `j` of the pinning of `H`, an
   index `a` of the pinning of `G` with `β_j^∨ ≫ L = α_a^∨` and `⟨α_a, y₀ ≫ L⟩ = ⟨β_j, y₀⟩`.
3. Over `K`, `IsConjugatingIso.groupHom_comp_baseChange_eq` turns the four conjugating
   isomorphisms into equalities `e ≫ i_K = ῑ ≫ Int(g)` of homomorphisms. The base change of `φ`
   satisfies `φ_K ≫ i'_K = i_K ≫ Int(y' y⁻¹)` (`baseChange_innerIso_eq_of_points`), and
   `ψ_K ≫ i'_{H,K} = i_{H,K}`.
4. On `K`-points, `f(δ_H) = γ_T`, and `f'(ψ(δ_H)) = γ_{T'} = φ(γ_T)`. The second equality holds
   because `i'(φ(γ_T)) = y' y⁻¹ γ_T y y'⁻¹ = y' γ_G y'⁻¹ = i'(γ_{T'})` and `i'` is a closed
   immersion. The centralizer of `γ_T` in `G_K(K)` lies in `T_K(K)` (`commute_iff_basePoints`,
   `mem_range_iff_basePoints`).
5. `comp_eq_comp_of_weyl` (module `TorusTransportWeyl`) gives `f_K ≫ φ_K = ψ_K ≫ f'_K`.
6. Base change along `Spec K → Spec F` is faithful on group schemes
   (`GaloisCocharacterDescent.faithful_algebraPullback`). So `f ≫ φ = ψ ≫ f'` over `F`.
