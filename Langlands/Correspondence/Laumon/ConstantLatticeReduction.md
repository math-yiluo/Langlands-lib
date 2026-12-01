# Constant sheaves are lattice reductions of `ℚ̄_ℓ`

Let `C` be an integral scheme with function field `K = K(C)`, `U` a nonempty open of `C`, `ℓ` a
prime and `Λ` a field with `ringChar Λ = ℓ`. The module `LisseTorsionModelInputs` defines when an
étale sheaf `F₀` of `Λ`-modules on `U` is a lattice reduction of a lisse `ℓ`-adic sheaf `F`
(`IsLatticeReduction`): there are a finite extension `E` of `ℚ_ℓ` inside `ℚ̄_ℓ`, a ring map
`φ : 𝒪_E → Λ`, bases of the generic monodromy of `F` (a `ℚ̄_ℓ`-representation of
`Gal(K^sep/K)`) and of the generic Galois module of `F₀` (a `Λ`-representation), both with `n`
elements, and matrices `A g` with entries in `𝒪_E` that are the matrices of `g` on the first
after the inclusion `𝒪_E ⊆ ℚ̄_ℓ` and on the second after `φ`.

## Main result

**`constantTorsionSheaf_isFiniteLocallyConstant_isLatticeReduction`.** For a field `Λ` with
`ringChar Λ = ℓ`, the constant étale sheaf `Λ_U = constantTorsionSheaf Λ U` is finite locally
constant (`Scheme.IsFiniteLocallyConstantSheaf`) and a lattice reduction of the constant lisse
sheaf `ℚ̄_ℓ = ProEtale.LisseSheaf.unit ℓ`.

This is the second clause of `LisseLatticeReductionStatement` (module `LisseTorsionModelInputs`),
whose finite field `Λ` is a special case; the result needs neither that `Λ` is finite nor that
`C` is a curve. Finite local constancy is weil-conjectures' instance
`Etale.isFiniteLocallyConstantSheaf_constantSheaf` (a constant sheaf with finitely generated
value is trivialised by the identity cover). The lattice reduction is
`isLatticeReduction_constantTorsionSheaf`.

## The lattice reduction

`isLatticeReduction_constantTorsionSheaf` takes `E = ℚ_ℓ`, the bottom intermediate field of
`ℚ̄_ℓ / ℚ_ℓ`, `n = 1` and `A g = 1` for every `g`. Its ring of integers is identified with `ℤ_ℓ`
by weil-conjectures' `PadicAlgCl.integersPadicIntHom`, injective
(`PadicAlgCl.injective_integersPadicIntHom`) and onto for the bottom field
(`PadicAlgCl.surjective_integersPadicIntHom_bot`), and `φ` is the composite
`𝒪_E ≅ ℤ_ℓ → ℤ/ℓ → Λ` (reduction modulo `ℓ`, then the map `ZMod ℓ → Λ`, which exists because
`Λ` has characteristic `ℓ`). Both bases have one element, so the two conditions say that both
representations are trivial; the matrices of the identity are `1` on both sides.

### The generic Galois module of `Λ_U`

The generic Galois module `torsionGenericMonodromy Λ U F₀` is the fibre, at weil-conjectures'
Galois point `Spec K^sep → Spec K` with the action of `Gal(K^sep/K)` by transport of structure,
of the pullback of `F₀` along the generic point `Spec K → U`.

- `Langlands.Sheaf.PointActionModules.fiberAct_const`: the action of a group on the fibre of a
  point (`fiberAct`) is trivial on a constant presheaf, since it commutes with the canonical maps
  into the fibre, and those of a constant presheaf all factor through the identification of its
  fibre with its value (`Point.presheafFiberConstIso`).
- `fiberAct_constantSheaf`: the same holds for the constant sheaf of a `Λ`-module `M`. The fibre
  map of the sheafification `M ⟶ M_C` of the constant presheaf is an isomorphism (weil-conjectures'
  `Point.isIso_presheafFiber_map_toSheafify_const`) and intertwines the two actions
  (`presheafFiber_map_fiberAct`).
- `sheafFiberRep_constantSheaf_ρ`: hence the representation on the fibre of a constant sheaf is
  trivial, and `sheafFiberRep_ρ_eq_one_of_iso` transports this along an isomorphism of sheaves.
- `torsionGenericMonodromy_constantTorsionSheaf_ρ`: the pullback of `Λ_U` along `Spec K → U` is
  the constant sheaf `Λ` on `Spec K` (weil-conjectures' `Scheme.upperStarConstantSheafIso`), so
  `Gal(K^sep/K)` acts trivially on the generic Galois module of `Λ_U`.
- `torsionGenericMonodromyConstantLinearEquiv`: that module is `Λ`, by the same isomorphism and
  the identification of the fibre of a constant sheaf with its value
  (`sheafFiberConstantSheafIso`). Its basis in the proof is the image of the standard basis of
  `Λ`.

### The generic monodromy of `ℚ̄_ℓ`

The generic monodromy `genericMonodromy C U ℓ F` is the representation of `Gal(K^sep/K)` on the
stalk of the pullback of `F` to `Spec K` at the geometric point
`Spec (AlgebraicClosure K^sep) → Spec K`, through the universal monodromy of lisse sheaves on
`Spec K`.

- `ProEtale.LisseMonodromy.rep_eq_one_of_iso`: an element of the fundamental group that acts
  trivially on the stalk of a lisse sheaf acts trivially on the stalk of any isomorphic one, by
  naturality of the monodromy (`LisseMonodromy.rep_naturality`).
- `ProEtale.LisseMonodromy.upperStarUnitIso`: the pullback of `ℚ̄_ℓ` along a morphism is `ℚ̄_ℓ`
  (weil-conjectures' `adicUpperStarUnitIso`).
- `ProEtale.LisseMonodromy.rep_upperStar_unit`: every monodromy acts trivially on the stalks of
  the pullback of `ℚ̄_ℓ`, since it acts trivially on those of `ℚ̄_ℓ` (weil-conjectures'
  `LisseMonodromy.rep_unit`).
- `ProEtale.LisseMonodromy.finrank_stalkSpace_upperStar_unit`: those stalks are lines
  (weil-conjectures' `finrank_globalSections_upperStar_adicConstantSheaf`).
- `genericMonodromy_unit_representation` and `finrank_genericMonodromy_unit`: hence the generic
  monodromy of `ℚ̄_ℓ` is the trivial representation of `Gal(K^sep/K)` on a line. Its basis in the
  proof is any basis with one element (`Module.finBasisOfFinrankEq`).
