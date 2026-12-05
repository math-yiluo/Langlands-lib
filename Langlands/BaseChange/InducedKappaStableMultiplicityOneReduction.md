# Reduction of the `κ`-stable multiplicity-one constituent to irreducibility of highest derivatives

Module `Langlands.BaseChange.InducedKappaStableMultiplicityOneReduction`.

## Statement

`InducedKappaStableMultiplicityOneFromHighestDerivativeIrreducibilityStatement.{u, uV}` is the
implication

> if `Langlands.AllFieldBZ.Derivative.GeneralLinearHighestDerivativeIrreducibility.{u, uV} F T`
> holds for every local-field package `F : AllFieldBZ.LocalFieldPackage.{u}` and all of its
> topological data `T`, then `InducedKappaStableMultiplicityOneStatement.{u, uV}` holds.

The hypothesis is the first assertion of Zelevinsky 1980, Theorem 8.1 (the highest positive
derivative of an irreducible smooth representation of `GL_N`, `N > 0`, is irreducible) over every
nonarchimedean local field, stated in
`Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearHighestDerivativeIrreducibilityStatement`.
The conclusion, from `Langlands.BaseChange.InducedKappaStableMultiplicityOneStatement`, says: for
a nonarchimedean local field `F` of any characteristic, `n > 0`, a block shape `B` of `n`, a
continuous `κ : Fˣ →* Circle`, and irreducible admissible smooth representations `π a` of
`GL_(B.size a)(F)` each admitting a `κ`-intertwiner, there are an irreducible smooth
representation `ρ₀` of `GL_n(F)` and a `κ`-intertwiner `A₀` of `ρ₀` such that `ρ₀` has
composition multiplicity one in the normalized product of the `π a`, whenever that product has
finite length.

`inducedKappaStableMultiplicityOneFromHighestDerivativeIrreducibility` proves the implication.
The hypothesis is used only at the package `AllFieldBZ.LocalFieldPackage.ofField F` of the field
in question, with the local-field data `LocalFieldData.ofInstances F` given by its instances.

## Proof

Fix `F`, `n`, `B`, `κ`, `π` and `κ`-intertwiners `A a` of the blocks (chosen from the
hypothesis), and write `P` for the normalized product
`((LocalFieldData.ofInstances F).normalizedProductInductionFunctor B).obj π`.

1. `Langlands.AllFieldBZ.Derivative.exists_twistStable_constituent` (module
   `Langlands.AllFieldBZ.Representation.Derivative.DetectedTwistStableConstituent`), applied to
   the hypothesis at `F`, gives an irreducible `D` of multiplicity one in `P` such that every
   smooth character `η` of `Fˣ` with `(η ∘ det) ⊗ P ≅ P` satisfies `(η ∘ det) ⊗ D ≅ D`.
2. The private lemma `isOpen_ker_circleCharacter` gives the open kernel of
   `η = Circle.toUnits ∘ κ` using `isLocallyConstant_circleCharacter`. Thus `η` is a smooth
   character of `Fˣ`.
3. The induced operator `inducedKappaIntertwiner B κ hκ _ A` of the block intertwiners (module
   `Langlands.BaseChange.CyclicInductionInducedIntertwiner`) satisfies
   `inducedKappaIntertwiner_comp`, which gives its intertwining relation from
   `(κ ∘ det) ⊗ P` to `P`. It is bijective by
   `inducedKappaIntertwiner_bijective` (module
   `Langlands.BaseChange.InducedKappaTwistedTraceDecompositionReduction`), since the blocks are
   irreducible. So `(η ∘ det) ⊗ P ≅ P`, and step 1 gives an equivalence
   `f : (η ∘ det) ⊗ D ≃ D`.
4. Take `ρ₀ = D` and the underlying linear map of `f` as `A₀`. The twist acts on the vector space
   of `D`, so `A₀` is an endomorphism of that space. It is nonzero by injectivity of `f` and
   `nontrivial_of_isIrreducible` for `D`. The intertwining relation of `f` is
   `f ((κ (det g)) • D g v) = D g (f v)`, which is the identity
   `D g ∘ A₀ = κ (det g) • (A₀ ∘ D g)` required by `IsKappaIntertwiner`.
5. For a finite-length witness `hfin` of `P`, `compositionMultiplicity ⟨P, hfin⟩ D = 1` follows
   from the multiplicity-one statement of step 1 by uniqueness of Jordan–Hölder multiplicities
   (`HasJordanHolderMultiplicity.unique` with `compositionMultiplicity_witness`).

## Relation to the literature

The paired page of `Langlands.BaseChange.InducedKappaStableMultiplicityOneStatement` derives the
target from Zelevinsky 1980, Theorem 6.1 (classification by multisegments) and Proposition 8.4.
The reduction uses the highest-derivative multiplicity argument of Proposition 8.4 (printed p. 196),
with irreducibility of the highest derivative from Theorem 8.1 as its hypothesis. The iterated
highest-derivative functor detects a unique constituent. The functor commutes with twisting, and
the twist on its rank-zero target is trivial. Thus each twist preserving the normalized product
also preserves the isomorphism class of the detected constituent.
