# Semilinear stalk transports along comparisons and shifts

The module `Langlands.Correspondence.Laumon.LocalFourierStalkTransport` studies the semilinear
transports `pointStalkSemilinearTransport` (module `Langlands.Correspondence.Laumon.PointStalkGalois`)
from which the stalk actions `pointStalkAction` are built. For a complex `C` on a strict special
fibre with action maps `act σ : L(s_σ)^* C ⟶ C` and a point `x` with `x ≫ s_σ = Spec(τ) ≫ x`, the
transport is `L(T_τ)^* Lx^* C ≅ Lx^* L(s_σ)^* C ⟶ Lx^* C`, the first map being the comparison
`pullbackSquareComparison` of the square. The module proves that the transport commutes with the
shifts and that an equivariant comparison of complexes along a map of special fibres intertwines
the transports. It supports `LocalFourierStalkComparison` and
`LocalFourierConcentrationReductionProof`.

## Declarations

All declarations are in the namespace `Langlands.Henniart.Laumon`.

Abstract categories:

- `transport_shift`: for functors `Fx`, `Fs`, `FT` commuting with the shifts, a transport
  `α₀ ≫ Fx(a)` with `a : Fs C ⟶ C` commutes with the shifts when its comparison `α₀` does.
- `transport_comparison_aux`: transports `θ ≫ Lx(a)` built from natural isomorphisms of pasted
  squares are intertwined by `Lx₂ K₂ ≅ Lx₁ Lg K₂ ⟶ Lx₁ K₁` for a map `Θ : Lg K₂ ⟶ K₁` that
  intertwines `a₂` and `a₁`. The objects and the transports are given through equalities and
  heterogeneous equalities, so that the lemma applies to them in whatever form they are written.

Derived pullbacks:

- `shiftedActionMaps Λ C act n`: the action maps `L(s_σ)^*(C⟦n⟧) ≅ (L(s_σ)^* C)⟦n⟧ ⟶ C⟦n⟧` of
  the shifted complex.
- `eqToHom_leftDerivedUpperStar_shift`: the transport of derived pullbacks along an equality of
  morphisms commutes with the shift isomorphisms.
- `pullbackSquareComparison_hom_app_shift`: the comparison `pullbackSquareComparison Λ sq` of a
  commutative square commutes with the shifts.
- `pointStalkSemilinearTransport_shiftedActionMaps`: the transport of `C⟦n⟧` with `shiftedActionMaps` is the
  conjugate, by the shift isomorphism of `Lx^*`, of the shift of the transport of `C`.
- `pointStalkSemilinearTransport_comparison`: let `g` be a map of strict special fibres with
  `g ≫ s_σ = s_σ ≫ g` (a `CommSq`), and `Θ : L(g)^* C₂ ⟶ C₁` with
  `L(s_σ)^*(Θ) ≫ act₁ σ = (comparison of the square) ≫ L(g)^*(act₂ σ) ≫ Θ`. For points `x₁` and
  `x₂ = x₁ ≫ g`, the map `Lx₂^* C₂ ≅ Lx₁^* L(g)^* C₂ ⟶ Lx₁^* C₁` intertwines the transports.
- `pointStalkSemilinearTransport_comparison_shift`: the same for `Θ : L(g)^* C₂ ⟶ C₁⟦n⟧` and the
  shifted action maps of `C₁`, with the equivariance written with the shift isomorphism of
  `L(s_σ)^*`.

## Proofs

**Shifts.** `transport_shift` is a computation with the naturality of the shift isomorphism of
`Fx` and the hypothesis on the comparisons. For derived pullbacks, the comparison of a square is
the composite of a composition isomorphism, the transport along the equality of the two
composites and the inverse of a composition isomorphism (`pullbackSquareComparison_hom_app`).
Each piece commutes with the shifts: the composition isomorphisms by `NatTrans.shift_app_comm`,
the transport by `eqToHom_leftDerivedUpperStar_shift`, proved by substituting the equality.
`pointStalkSemilinearTransport_shiftedActionMaps` follows from `transport_shift` with
`pullbackSquareComparison_hom_app_shift` as the hypothesis on the comparisons.

**Comparison.** After substituting `x₂ = x₁ ≫ g`, the comparison of the square of `x₁ ≫ g` is the
paste of the squares of `x₁` and of `g` (`pullbackSquareComparison_paste`, module
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Condensed.CondensedPullbackCoherence`). The claim is then
`transport_comparison_aux`: by the naturality of the composition isomorphism and of the
comparison of the square of `x₁`, the pasting identity, and the image under `Lx₁^*` of the
equivariance of `Θ`. The transports are identified with their defining composites by
`pointStalkSemilinearTransport_eq`. The shifted version is the unshifted one for `C₁⟦n⟧` with
`shiftedActionMaps`.
