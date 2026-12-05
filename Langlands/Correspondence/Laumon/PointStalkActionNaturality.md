# Naturality and shift compatibility of the stalk actions

Module `Langlands.Correspondence.Laumon.PointStalkActionNaturality`. It imports
`PointStalkGalois` and `LocalFourierComparison`.

## Setting

Let `C` be a complex on the special fibre `strictChartSpecial ι f` of a strict chart, with maps
`act σ : L(s_σ)^* C ⟶ C` for the Galois automorphisms `s_σ` of the special fibre. Let
`x : Spec F → strictChartSpecial ι f` be a point and `τ : F →+* F` a ring endomorphism with the
semilinear point condition `x ≫ s_σ = Spec.map τ ≫ x`. For an inertia element `τ` is the identity
and `x` is fixed by `s_σ`; for a Frobenius element `τ` is the induced automorphism of the residue
field, as in the finite-origin phase (`strictResidueGalois`). The stalk action `pointStalkAction`
acts on the stalk complex `pointStalkComplex Λ f C x = RΓ(R(toSpecZ)_*(Lx^* C))`. It is the
adjoint of the semilinear transport `pointStalkSemilinearTransport`, followed by the right derived
functors (module `PointStalkGalois`).

In the naturality results, `g` maps the special fibre of a strict chart `f₁` to that of a strict
chart `f₂`, and the points `x₁` and `x₂ = x₁ ≫ g` satisfy the point condition with the same `τ`.
The Library lemma `pointStalkAction_comp_pointComplexMap` (module `LocalFourierLisseLift`) treats
maps of complexes on one special fibre.

## Results

| Declaration | Content |
| --- | --- |
| `pointStalkSemilinearTransport_naturality` | the semilinear transports commute with the map of stalks `Lx₁^*(M)` induced by a map `M : L(g)^* C₂ ⟶ C₁` that intertwines `act₂` and `act₁`, where `x₁ ≫ g = x₂` and the Galois automorphisms commute with `g` |
| `pointStalkAction_comp_pointComplexMap_pullback` | under the same hypotheses, the stalk actions on `C₂` at `x₂` and on `C₁` at `x₁` are intertwined by the induced map of stalk complexes `pointComplexMap Λ (CompOfEq.hom.app _ ≫ Lx₁^* M)` |
| `shiftedChartAction` | the maps `L(s_σ)^*(C[n]) ≅ (L(s_σ)^* C)[n] ⟶ C[n]` induced by `act σ` |
| `pointStalkAction_shiftedChartAction` | the stalk action on `C[n]` for `shiftedChartAction` corresponds to the shift by `[n]` of the stalk action on `C`, through `pointStalkShiftIso` |

## Proofs

Both results are diagram chases. The chase is proved first for abstract categories, functors
and natural isomorphisms (the private lemmas `transport_naturality_aux` and
`stalkAction_naturality_aux`, and `homEquiv_shift_aux`, `stalkAction_shift_aux`), whose category
and shift structures are implicit arguments fixed by unification. The derived pullbacks, pushforwards and sections are then
substituted.

For the shift, `stalkAction_shift_family_aux` takes the transports and actions as families over
all objects. The Library statement about transports (`pointStalkSemilinearTransport_eq`) is
passed as such a family and is instantiated at the shifted object `C[n]` only inside the abstract
proof. Instantiating it directly at `C[n]` makes the elaborator and the kernel compare large
derived-category terms.

The instance `commShift_leftDerivedUpperStarCompOfEq_hom` records that the comparison
`leftDerivedUpperStarCompOfEq` commutes with the shifts, by reduction to
`leftDerivedUpperStarComp`.
