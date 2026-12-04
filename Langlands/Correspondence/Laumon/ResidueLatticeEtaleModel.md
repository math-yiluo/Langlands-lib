# Étale realization of the residue of an integral lattice

Throughout, `ℓ` is a prime, `E` is a finite extension of `ℚ_ℓ` inside the
chosen algebraic closure (`FiniteIntermediateField ℓ`), `𝒪_E` is its ring of
integers (`integers ℓ E.1`) and `κ = ResidueFieldCoeff ℓ E.1` is the lift to
`Type (u + 1)` of its finite residue field `integersResidueField ℓ E.1`. For a
scheme `X` in universe `u`, an integral module object is a module object `M`
over the condensed ring object of `𝒪_E` in abelian sheaves on the pro-étale
site of `X`.

## Declarations

- `latticeResidueSheaf X` is the functor that takes ordinary scalar extension
  of an integral module object along the map to the condensed residue field
  (`Mod.extendScalars (padicIntegersToResidueField X ℓ E.1)`) and then regards
  the result as an ordinary pro-étale sheaf of `κ`-modules
  (`residueFieldModuleSheaf X ℓ E.1`).

- `upperStarLatticeResidueIsoConstant`: let `p : W ⟶ X` be any morphism and
  `b` an isomorphism from the free module object of rank `n` over the
  condensed ring of `𝒪_E` on `W` to the pullback of `M` along `p`. Then the
  pullback along `p` of `latticeResidueSheaf X` applied to `M` is isomorphic
  to the constant sheaf on the pro-étale site of `W` with value `κ^n`. The
  isomorphism is the composite of the commutation of
  `residueFieldModuleSheaf` with pullback, the extended basis
  `extendScalarsCoverBasis` of `b`, the identification of
  `residueFieldModuleSheaf` through the residue field section, and the
  identification of the free module object over the finite field with the
  constant sheaf of coordinate vectors.

- `exists_etale_latticeResidue`: if in addition `p` is weakly étale,
  surjective and quasi-compact, there is a sheaf `B` of `κ`-modules on the
  small étale site of `X` that is finite locally constant
  (`Scheme.IsFiniteLocallyConstantSheaf`) and whose comparison pullback
  `comparisonUpperStar` to the pro-étale site is isomorphic to
  `latticeResidueSheaf X` applied to `M`. The single arrow `p` is a
  pro-étale covering, and over it the residue sheaf has the finite constant
  model of the previous item. The proof applies the criterion
  `Scheme.proEtale_lisse_origin`; its two hypotheses, finite geometric stalks
  and local finite constant models, are supplied by
  `finite_geometricStalk_of_finite_models` and `finiteModels_over`.

- `residue_latticeTransition_entry` computes the transition of the extended
  frame on the overlap `W ×_X W`. If the `(j, i)` entry of the transition
  `finiteFreeTransitionOnOverlap` of `b` with itself is the scalar given by a
  continuous function `s : W ×_X W → 𝒪_E`, then the `(j, i)` entry of the
  transition of the extended frame with itself is the scalar given by the
  composite of `s` with the residue map `𝒪_E → integersResidueField ℓ E.1`.
  The proof combines the comparison of overlap transitions under scalar
  extension (`extendScalars_map_finiteFreeTransitionOnOverlap`, using the unit
  of the extension–restriction adjunction and
  `extendScalarsCoverBasis_unit`), the extraction of entries under scalar
  extension (`finFreeEntry_extendScalars`) and the section formula
  `Γ_map_padicIntegersToResidueField` for the map to the residue field.
