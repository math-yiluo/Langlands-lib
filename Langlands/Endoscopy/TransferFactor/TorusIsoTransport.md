# Toral data along an isomorphism of tori over `F`

Module `Langlands.Endoscopy.TransferFactor.TorusIsoTransport`.

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), proof of
Theorem 3.7.A (pp. 28–29): two admissible embeddings of `T_H` differ by an inner automorphism
`Int(x)`, `x ∈ G_sc(K)`, which restricts to an `F`-isomorphism `φ : T → T'` of the maximal tori.
This module supplies the lattice-level and root-level consequences of such a `φ` used to carry the
choices of LS §3 from `T` to `T'`.

## Lattices

- `splitCharactersCongr K φ : X^*(T_K) ≃+ X^*(T'_K)`, `χ ↦ χ ∘ φ_K⁻¹`, and
  `splitCocharactersCongr K φ : X_*(T_K) ≃+ X_*(T'_K)`, `ν ↦ φ_K ∘ ν`, with their evaluation
  lemmas. `splitCharactersCongr_galois` and `splitCocharactersCongr_galois` show that they commute
  with the actions of `Aut(K/F)` (`φ` is defined over `F`).
- `pointValues_pointImage`, `pointValues_congr`: the character values of the image `φ(γ)` of an
  `F`-point `γ` are `χ'(φ(γ)) = (χ' ∘ φ_K)(γ)`; hence `χ ∘ φ_K⁻¹` takes at `φ(γ)` the value of
  `χ` at `γ`.

## Roots

Suppose `i : T → G` and `i' : T' → G` satisfy `f ∘ i_K = i'_K ∘ φ_K` for an automorphism `f` of
`G_K`.

- `image_rootSet_of_transport`, `mem_rootSet_of_transport`, `mem_rootFinset_of_transport`:
  `splitCharactersCongr K φ` carries the roots of `T_K` in `G_K` onto those of `T'_K`. This is the
  Library's `roots_image_of_transport`, specialised to base change to `K`.
- `baseChange_comp_of_comp_eq`, `mem_rootFinsetFrom_of_transport`: if moreover the embeddings
  `T_H → T` and `T'_H → T'` correspond under `φ` and an isomorphism `ψ : T_H ≅ T'_H`, and the
  inclusions of `T_H`, `T'_H` into `H` correspond under `ψ`, then the roots of `T` coming from `H`
  correspond as well.

## Density

`baseChange_innerIso_eq_of_points`: let `T` be a torus over `F`, `K` a separable closure of `F`,
and `x ∈ G(K)`. If `i'(φ(t)) = x i(t) x⁻¹` for every `t ∈ T(K)`, then `Int(x) ∘ i_K = i'_K ∘ φ_K`
as homomorphisms `T_K → G_K`. The `K`-scheme `T_K` is smooth, hence reduced, and its `K`-points
are dense (`hasDenseRationalPoints_of_smooth_of_isSepClosed`), so two morphisms from it to the
affine `G_K` that agree on `K`-points are equal (`hom_ext_of_denseRationalPoints`). On `K`-points
the two sides are `t ↦ x i(t) x⁻¹` and `t ↦ i'(φ(t))` (`basePoints_comp_baseChange_innerIso`,
`basePoints_comp_baseChange`).
