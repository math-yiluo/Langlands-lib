# Admissible embeddings of tori are isometries of toral forms

Let `G` and `H` be group schemes over a field `F`, `K` an algebraically closed extension of
`F`, and `d_G`, `d_H` Galois pinning data for `G` and `H` over `K`, with pinned split tori
`T̄_G ⊆ G_K` and `T̄_H ⊆ H_K` and root data `P_G`, `P_H`. Let
`ℓ : X_*(T̄_H) ≃ X_*(T̄_G)` be an isomorphism of cocharacter lattices. Following
Langlands–Shelstad, *On the definition of transfer factors*, §1.3, a homomorphism of tori
`f : T_H → T` over `F`, for maximal tori `i_H : T_H → H` and `i : T → G`, is an *admissible
embedding* (the Library predicate `IsAdmissibleEmbedding d_G d_H ℓ i i_H f`) if there are
`h ∈ G(K)`, `h_H ∈ H(K)` and isomorphisms `e : T̄_G ≅ T_K`, `e_H : T̄_H ≅ T_{H,K}` such that `e`
is conjugation by `h`, `e_H` is conjugation by `h_H` (Library `IsConjugatingIso`), and
`f_K ∘ e_H = e ∘ ℓ` on cocharacters.

Let `D_G`, `D_H` be bilinear forms on the Lie algebras `Lie(G_K)(K)` and `Lie(H_K)(K)`,
invariant under the adjoint actions of `G_K(K)` and `H_K(K)`. The restriction of `D_G` to the
pinned torus, read in toral coordinates, is the form `q_G = toralForm d_G D_G` on
`Hom(X^*(T̄_G), K)`; transferring it along the transpose `ℓ^∨ : X^*(T̄_G) ≃ X^*(T̄_H)` of `ℓ`
gives the form `Q = transferForm P_H P_G ℓ q_G` on `Hom(X^*(T̄_H), K)`. The module shows that if
`D_H` restricted to the pinned torus of `H` is `Q`, then the differential of every admissible
embedding is an isometry from `D_H` to `D_G` on the Lie algebras of the tori. This is the toral
form of the compatibility of invariant forms with the matching of tori between a group and an
endoscopic group.

## Declarations

Namespace `Langlands.Endoscopy.TransferFactor`.

- `comp_eq_transpose pG pH ℓ φ hφ χ`: for split pinnings `pG`, `pH` over a field and a
  morphism of tori `φ : T̄_H → T̄_G` with `y ≫ φ = ℓ y` for every cocharacter `y`, the
  character `φ ≫ χ` of `T̄_H` is `transpose P_H P_G ℓ χ`.
- `targetMapLinear_hom_inv e x`: for an isomorphism `e` of commutative group schemes over a
  field, the differential of `e` undoes the differential of `e⁻¹`.
- `IsAdmissibleEmbedding.isometry hf D_G hD_G D_H hD_H hQ x y` (assuming `[IsAlgClosed K]` and
  that `T`, `T_H` are affine): for an admissible embedding `f`, invariant forms `D_G`, `D_H` as
  above, and `hQ : D_H(t(ξ), t(ζ)) = Q(coord ξ, coord ζ)` for tangent vectors `ξ`, `ζ` of the
  pinned torus of `H` with toral vectors `t(ξ)` and toral coordinates `coord ξ`,
  `D_G(d i_K(d f_K(x)), d i_K(d f_K(y))) = D_H(d i_{H,K}(x), d i_{H,K}(y))` for all tangent
  vectors `x`, `y` of `T_{H,K}`.

## Proofs

`comp_eq_transpose`: by the Library's characterization of the transpose
(`RootDatumTranspose.transpose_eq`) it suffices that `⟨φ ≫ χ, y⟩_H = ⟨χ, ℓ y⟩_G` for all
cocharacters `y`. The pairings of the pinned root data are the lattice pairings of the tori
(`isRootDatum.1`), given by `⟨χ, y⟩ = y ≫ χ ∈ End(𝔾_m) = ℤ`, and `y ≫ φ ≫ χ = ℓ y ≫ χ`.

`targetMapLinear_hom_inv`: on kernels the differential is postcomposition, and
`e⁻¹ ≫ e = 𝟙`.

`IsAdmissibleEmbedding.isometry`: unpack the admissible embedding into `h`, `e`, `h_H`, `e_H`.
Put `φ = e_H ≫ f_K ≫ e⁻¹ : T̄_H → T̄_G`; the cocharacter condition gives `y ≫ φ = ℓ y`, so
`φ ≫ χ = ℓ^∨ χ` by `comp_eq_transpose`, and by naturality of toral coordinates
(`toralCoord_targetMapLinear`) `coord(dφ τ) = coord(τ) ∘ ℓ^∨`. For a tangent vector `x` of
`T_{H,K}` put `τ = d(e_H⁻¹)(x)`. The differential form of the conjugating property
(`IsConjugatingIso.targetMapLinear_eq`) gives `d i_{H,K}(x) = Ad(h_H)(t(τ))`, and, since
`f_K ∘ e_H = e ∘ φ`, also `d i_K(d f_K(x)) = Ad(h)(t(dφ τ))`. By invariance the adjoint actions
drop out, so the left side is
`D_G(t(dφ τ), t(dφ τ')) = q_G(coord τ ∘ ℓ^∨, coord τ' ∘ ℓ^∨) = Q(coord τ, coord τ')`
(`toralVector_eq`, `toralForm_apply`, `transferForm_apply`), which is
`D_H(t(τ), t(τ')) = D_H(d i_{H,K}(x), d i_{H,K}(y))` by `hQ` and invariance.
