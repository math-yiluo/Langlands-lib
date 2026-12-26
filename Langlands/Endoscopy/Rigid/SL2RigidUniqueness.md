# Rigid `SL₂` cocycles with the same restriction to `u` are cohomologous

Module `Langlands.Endoscopy.Rigid.SL2RigidUniqueness`, namespace `Langlands.Endoscopy.Rigid.SL2`.

## Main result

`rigidH1_mk_eq_of_restrictCocycle_eq (z₁ z₂ : RigidCocycle W SL₂(K) (Subgroup.center SL₂(K)))
(h : restrictCocycle W z₁ = restrictCocycle W z₂) : RigidH1.mk W z₁ = RigidH1.mk W z₂`, for `F` a
nonarchimedean local field, `K/F` Galois and any extension `W : UExtension F K`. It is used in
`Langlands.Endoscopy.Rigid.SL2RigidH1Proof` to show that a class of `H¹(u → W, μ₂ → SL₂)` is
determined by the restriction of a representing cocycle to `u`.

Mathematical origin: the fibres of `H¹(u → W, Z → G) → Hom(u, Z)` are described by twisting, and
the fibre through `z₁` is a quotient of `H¹(Γ, G_{z₁})` for the inner form `G_{z₁}` of `G`
defined by `z₁`. For `G = SL₂` the inner forms are simply connected, and Kneser's theorem
(`H¹(F, G') = 1` for simply connected `G'` over a `p`-adic field) makes the fibre a point. See
T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016) (source id
`kaletha-rigid-inner-forms-2016`), §3.

## Kneser's theorem for a twisted cocycle

`exists_twisted_coboundary_of_twistedCocycle W hC hzc y b hb hby`: let `C` be a simply connected
group scheme over `F` (`IsSimplyConnected C`), `zc : Zc ⟶ C` a central monomorphism,
`y` a rigid cocycle of `[Zc → C]` on `K`-points, and `b : Γ → C(K)` locally constant with
`b(σ τ) = b(σ) · y(w) σ(b(τ)) y(w)⁻¹` whenever `w ↦ σ`. Then there is `h ∈ C(K)` with
`b(σ) = h⁻¹ y(w) σ(h) y(w)⁻¹` for all `w ↦ σ`.

Proof. The Library theorem `exists_rigidInnerTwist_of_cocycle` (module
`Langlands.Endoscopy.Rigid.InnerTwistExistence`) gives a rigid inner twist `C ≅ C'` over `K`
whose isomorphism `ψ` on `K`-points (`isoPoints`) carries the action twisted by `y` to the Galois
action of `C'`. `C'` is simply connected by `isSimplyConnected_of_localGroupIso` (module
`Langlands.Endoscopy.Rigid.DerivedCentreFirstInjective`). The transported function `ψ ∘ b` is a
locally constant cocycle of `Γ` in `C'(K)`, hence a coboundary by Kneser's theorem in the form of
the Library theorem `Langlands.Endoscopy.LocalDuality.simplyConnectedH1`. Pulling back along `ψ`
gives `h`. The argument follows the Library theorem `exists_twisted_coboundary` (same module),
with that theorem's centrality hypothesis replaced by the twisted cocycle identity.

## `SL₂` as a group scheme

- `slPoints F K : (SpecialLinear.groupScheme (Fin 2) F)(K) ≃* SL₂(K)` is the Library comparison
  `specialLinearPointsEquiv (Iso.refl _)`; it is Galois equivariant (`slPoints_smul`,
  `slPoints_symm_smul`) and equals `SpecialLinear.affinePointsEquiv` (`slPoints_apply`).
- `mono_scalarRootsOfUnityHom`: the scalar embedding `μ₂ → SL₂`
  (`SpecialLinear.scalarRootsOfUnityHom 2`) is a monomorphism, by
  `SpecialLinear.scalarRootPoints_injective`. `isAffineHom_mu`: `μ₂` is affine over `F`.
- `sectionsMap F K : K →+* Γ(Spec K)` is the inverse of `Corepresented.affineSectionsIso`, and it
  is injective (`sectionsMap_injective`). `pointsEquiv_eq_map_slPoints` compares the matrix of a
  point over the test object `Spec K` with `slPoints` through `sectionsMap`, by
  `Corepresented.pointsEquiv_eq_affinePointsEquiv`.
- `slPoints_symm_mem_pointSubgroup`: a central element `r · 1` (`r² = 1`) of `SL₂(K)` lies in
  `pointSubgroup K (SpecialLinear.scalarRootsOfUnityHom 2)`. It is the image of the point of `μ₂`
  given by `r`: compare matrices after `sectionsMap` using
  `SpecialLinear.pointsEquiv_scalarRootPoints` and `SpecialLinear.scalarRootMatrix_map`.

## Proof of the main result

- `cocycle_incl_mul`: `z(x v) = z(x) z(v)` for `x ∈ u`, since `u` acts trivially on `SL₂(K)`.
- `fibre_congr`: `B(w) = z₂(w) z₁(w)⁻¹` is constant on the fibres of `W → Γ`. If
  `v = x w` with `x ∈ u`, then `B(v) = c B(w) c⁻¹` for the common central value
  `c = z₁(x) = z₂(x)` (`restrictCocycle_mem`), so `B(v) = B(w)`.

Choose a continuous section `s` of `W → Γ` (`Global.LocalSection.nonempty`) and put
`b(σ) = slPoints⁻¹(B(s σ))`. It is locally constant because `z₁`, `z₂` are and `s` is
continuous. The cocycle identities of `z₁`, `z₂` give
`B(v w) = B(v) · z₁(v) v(B(w)) z₁(v)⁻¹`, which with `fibre_congr` is the twisted cocycle
identity for `b` and `y = slPoints⁻¹ ∘ z₁`. Here `y` is a rigid cocycle of
`[μ₂ → SL₂]` (`mapRigidCocycle` with `slPoints_symm_mem_pointSubgroup`). The previous theorem
applies to `C = SL₂`, simply connected by the Library theorem `SpecialLinear.isSimplyConnected`,
with the central embedding of `μ₂` (`SpecialLinear.isCentral_scalarRootsOfUnityHom`). It gives
`h` with `B(w) = a⁻¹ z₁(w) w(a) z₁(w)⁻¹` for `a = slPoints h`. Hence
`z₂(w) = a⁻¹ z₁(w) w(a)`, which is the relation defining `RigidH1`.
