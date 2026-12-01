# Finite locally constant sheaves are determined by their generic Galois modules

The module `Langlands.Correspondence.Laumon.FiniteLocallyConstantGenericIsoProof` proves
`Langlands.Henniart.Laumon.FiniteLocallyConstantGenericIsoStatement`, stated in
`Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs`, as the theorem
`finiteLocallyConstantGenericIso`. Its universe is the universe `u` of the statement.

## The statement

Let `C` be a scheme with `IsIntegral C` and `IsLocallyNoetherian C`, `K = C.functionField`, and
`U` an open of `C` with `Nonempty U` such that `C.presheaf.stalk x` is integrally closed for every
`x ∈ U`. Let `Λ` be a finite field in `Type (u + 1)` and `G₁`, `G₂` étale sheaves of
`Λ`-modules on `U` with `IsFiniteLocallyConstantSheaf`. If `torsionGenericMonodromy Λ U G₁` and
`torsionGenericMonodromy Λ U G₂` are isomorphic in `Rep Λ Gal(K^sep/K)`, then `G₁ ≅ G₂`.

Mathematically this is SGA 1, Exposé V, §7 (printed p. 115: on a connected locally noetherian
scheme, étale coverings are finite sets with a continuous action of `π₁`), together with
Proposition 8.2 (printed p. 117: for `U` normal, `π₁(Spec K) → π₁(U)` is surjective) and
Proposition 6.9 (printed p. 113: surjectivity makes pullback to `Spec K` fully faithful). The
Lean proof uses the surjectivity only in the form of transitivity of `Gal(K^sep/K)` on the fibres
of connected covers, which avoids any continuity statement for `Gal(K^sep/K) → π₁(U)`.

## Statements

All in the namespace `Langlands.Henniart.Laumon`; `curveGenericPoint C U : Spec K ⟶ U` is the
Library's generic point of `U` (`Langlands.Correspondence.Laumon.BoundaryMonodromy`).

- `curveGenericPoint_isPreimmersion` (instance): for `C` integral and `U` a nonempty open,
  `curveGenericPoint C U` is a preimmersion.
- `genericPoint_mem_range_curveGenericPoint`: the generic point of `U` lies in the image of
  `curveGenericPoint C U`.
- `exists_galoisToFundamentalGroup_smul_eq`: let moreover `C` be locally noetherian and the local
  rings of `C` at the points of `U` be integrally closed. Let `s` be the geometric generic point
  `Spec K^sep → Spec K → U` (weil-conjectures' `FiniteEtale.pointOfAlgebra` applied to
  `curveGenericPoint C U`), and `G` a fundamental group of the finite étale fibre functor at `s`
  (Mathlib's `CategoryTheory.PreGaloisCategory.IsFundamentalGroup`), a compact topological
  group. Then for every connected finite étale `U`-scheme `P` and any two points `x`, `y` of its
  geometric fibre at `s` there is `σ ∈ Gal(K^sep/K)` such that the image of `σ` under
  weil-conjectures' `FiniteEtale.galoisToFundamentalGroup` sends `x` to `y`.
- `finiteLocallyConstantGenericIso : FiniteLocallyConstantGenericIsoStatement.{u}`.

## Proofs

- `curveGenericPoint_isPreimmersion`: composed with the open immersion `U.ι`, the generic point
  is `C.fromSpecStalk (genericPoint C)` (Mathlib's `Opens.fromSpecStalkOfMem_ι`), a
  preimmersion by Mathlib's instance for `fromSpecStalk`; a morphism whose composite with an
  immersion is a preimmersion is one (`IsPreimmersion.of_comp`).
- `genericPoint_mem_range_curveGenericPoint`: the closed point of `Spec K` goes to the generic
  point of `C` (`fromSpecStalk_closedPoint`), and the generic point of `C` is the image of the
  generic point of `U` under `U.ι` (`genericPoint_eq_of_isOpenImmersion`); `U.ι` is injective.
- `exists_galoisToFundamentalGroup_smul_eq`: the open `U`, a nonempty open of an irreducible
  space, is irreducible and locally noetherian, and its local rings, isomorphic to those of `C`
  (`Opens.stalkIso`), are integrally closed domains. By
  `FiniteEtale.isConnected_pullback_of_genericPoint_mem_range`
  (`Langlands.AlgebraicGeometry.FiniteEtale.GenericFiberConnected`), applied to the preimmersion
  `curveGenericPoint C U`, the generic fibre `P ×_U Spec K` is connected. By
  `FiniteEtale.exists_galoisToAut_eq` (same module) some `σ` with `galoisToAut σ x = y` exists,
  and the image of `σ` in `G` acts as `galoisToAut σ` (`galoisToFundamentalGroup_smul`).
- `finiteLocallyConstantGenericIso`. Let `s` be the geometric generic point as above and `π` a
  fundamental group at `s` (weil-conjectures' `FiniteEtale.exists_isFundamentalGroup`; `U` is
  connected), and `ρ = galoisToFundamentalGroup : Gal(K^sep/K) →* π`. Let `ιᵢ` be
  `galoisFiberUpperStarModuleIso Λ K^sep (curveGenericPoint C U) Gᵢ`
  (`Langlands.Correspondence.Laumon.GenericStalkGaloisAction`), the identification of the
  underlying module of `torsionGenericMonodromy Λ U Gᵢ` with the stalk `(Gᵢ)_s`. The given
  isomorphism `e` of generic Galois modules defines a `Λ`-linear isomorphism
  `φ = ι₂ ∘ e ∘ ι₁⁻¹ : (G₁)_s ≃ (G₂)_s`.
  1. `φ` commutes with the action of `ρ σ` for every `σ`: by
     `galoisFiberUpperStarModuleIso_hom_fiberRepresentation`, `ιᵢ` carries the action of `σ` on
     the generic Galois module to the action `galoisAct (ρ σ)` on `(Gᵢ)_s`, and `e` is
     `Gal(K^sep/K)`-equivariant (`Rep.hom_comm_apply`).
  2. `φ` commutes with the action of every `g ∈ π`, by
     `IsFiniteLocallyConstantSheaf.galoisAct_comm_of_isPretransitive` with the transitivity
     hypothesis supplied by `exists_galoisToFundamentalGroup_smul_eq`.
  3. So `φ` is an isomorphism `R.obj G₁ ≅ R.obj G₂` (`Rep.mkIso`) for weil-conjectures'
     functor `R = Scheme.galoisRepFunctor` from finite locally constant sheaves of `Λ`-modules
     on `U` to `Rep Λ π`, which sends a sheaf to its stalk at `s` with the action `galoisAct`.
     On the connected scheme `U` this functor is full and faithful (weil-conjectures' instances
     in `WeilConjectures.EtaleCohomology.Purity.RealSheaves.LocalSystems`, the Lean form of
     SGA 1, Exposé V, §7), so the isomorphism lifts to an isomorphism of finite locally constant
     sheaves (`Functor.FullyFaithful.preimageIso`), whose underlying isomorphism of sheaves is
     `G₁ ≅ G₂`.

`lean_check` reports that `finiteLocallyConstantGenericIso` depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Declarations used

From the Library:

- `Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs`:
  `FiniteLocallyConstantGenericIsoStatement`;
- `Langlands.Correspondence.Laumon.LisseTorsionModelInputs`: `torsionGenericMonodromy`;
- `Langlands.Correspondence.Laumon.BoundaryMonodromy`: `curveGenericPoint`;
- `Langlands.Correspondence.Laumon.GenericStalkGaloisAction`: `galoisFiberUpperStarModuleIso`,
  `galoisFiberUpperStarModuleIso_hom_fiberRepresentation`,
  `AlgebraicGeometry.Scheme.IsFiniteLocallyConstantSheaf.galoisAct_comm_of_isPretransitive`;
- `Langlands.AlgebraicGeometry.FiniteEtale.GenericFiberConnected`:
  `AlgebraicGeometry.Scheme.FiniteEtale.isConnected_pullback_of_genericPoint_mem_range`,
  `AlgebraicGeometry.Scheme.FiniteEtale.exists_galoisToAut_eq`.

From weil-conjectures: `AlgebraicGeometry.Scheme.IsFiniteLocallyConstantSheaf` with `galoisAct`,
`AlgebraicGeometry.Scheme.galoisRepFunctor` and its `Full` and `Faithful` instances,
`AlgebraicGeometry.Scheme.FiniteEtale.exists_isFundamentalGroup`, `pointOfAlgebra`,
`galoisToFundamentalGroup`, `galoisToFundamentalGroup_smul`, `pointSmallEtale`.

From Mathlib: `AlgebraicGeometry.IsPreimmersion`, `IsPreimmersion.of_comp`,
`AlgebraicGeometry.Scheme.Opens.fromSpecStalkOfMem_ι`,
`AlgebraicGeometry.Scheme.fromSpecStalk_closedPoint`,
`AlgebraicGeometry.genericPoint_eq_of_isOpenImmersion`,
`AlgebraicGeometry.Scheme.Opens.stalkIso`, `IsIntegrallyClosed.of_equiv`, `Rep.mkIso`,
`Rep.hom_comm_apply`, `Representation.equivOfIso`, `Representation.Equiv`,
`CategoryTheory.Functor.FullyFaithful.ofFullyFaithful`,
`CategoryTheory.Functor.FullyFaithful.preimageIso`, `CategoryTheory.ObjectProperty.ι`,
`SeparableClosure`.

## Source

SGA 1 (Grothendieck, *Revêtements étales et groupe fondamental*, recomposed edition
arXiv:math/0206203v2), Exposé V, §7, printed p. 115; Proposition 6.9, printed p. 113;
Proposition 8.2, printed p. 117.
