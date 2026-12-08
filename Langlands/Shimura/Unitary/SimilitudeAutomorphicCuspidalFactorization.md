# Tensor factorization of the irreducible pieces of the Harris forms of trivial positive real character

Lean module: `Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalFactorization`.

Let `D : CentralSimpleUnitaryData E K A n` be central simple unitary data with Harris signature
charts `C`, and assume `A` is a division algebra (`hD : D.IsDivision`). Write `GG` for the
similitude group scheme `D.rationalGroupScheme` over `ℚ` and `𝒜_1` for the Harris automorphic
forms of trivial positive real character,
`D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1`.

The module `Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalDecomposition` splits `𝒜_1`
into pieces `M = Φ⁻¹(V)`, one for each irreducible summand `V` of the cuspidal spectrum of
`L²([GG])`. This module shows that each such piece is a tensor product `W ⊗ Y` of an irreducible
admissible `(𝔤_ℂ, K_∞)`-module `W` and an irreducible admissible representation `Y` of
`GG(𝔸_f)`. It applies the abstract theorem `exists_tensorFactorization_of_finiteAction` of
`Langlands.Automorphic.PlaceComponentFiniteActionFactorization` and supplies its hypotheses
from the `L²` side.

## Setting

The section `Factorization` uses the same data as the section `Decomposition` of
`Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalDecomposition`:

* `hsmooth`, `rho`, `hrho`, `hN`, `hPD` and `hG` (smoothness, a closed matrix representation,
  the parabolic dynamic statement and connected reductivity);
* a maximal compact subgroup `K₀` of `GG(𝔸)` (`hK₀`) whose archimedean factor
  `K_∞ = K₀.comap ofInfinite` is `D.infiniteRealMaximalCompact C` (`hK₀inf`).

`Φ = D.cuspidalL2Map …` is the injective map `𝒜_1 → L²([GG])`. On `𝒜_1` the module uses three
actions:

* `κ = D.cuspidalKAction …` of `K_∞`;
* the Lie algebra action `πA = D.automorphicCharacterLieAction` of `𝔤_ℂ`;
* the finite adelic action `σA = D.automorphicCharacterFiniteAction` of `GG(𝔸_f)`.

## Results

* `isLocallyFinite_cuspidalKAction`: every form lies in a finite-dimensional `κ`-stable
  subspace (`PlaceComponent.IsLocallyFinite`).
* `isWeaklyContinuous_cuspidalKAction`: for every linear form `ℓ` on `𝒜_1` and every form `φ`,
  the function `k ↦ ℓ(κ(k) φ)` on `K_∞` is continuous (`PlaceComponent.IsWeaklyContinuous`).
* `isAdmissible_inf_fixedVectors V hV hVS U hU`: let `V` be an irreducible closed
  subrepresentation of `L²([GG])` contained in the cuspidal subspace and `U` an open subgroup of
  `GG(𝔸_f)`. Then the forms of `Φ⁻¹(V)` fixed by `U` under `σA`
  (`PlaceComponent.levelPart σA (V.comap Φ) U`) form a `κ`-admissible space: every continuous
  finite-dimensional matrix representation of `K_∞` occurs in it with finite multiplicity.
* `exists_isOpen_automorphicCharacterFiniteAction_eq`: every form is fixed under `σA` by an open
  subgroup of `GG(𝔸_f)`.
* `exists_cuspidalTensorFactorization V hV hVS hM0 hMs hMf hirr`: let `V` be as above, and assume
  `M = Φ⁻¹(V)` is nonzero (`hM0`), stable under `κ`, `πA` (`hMs`) and `σA` (`hMf`), and has no
  jointly stable subspaces other than `0` and `M` (`hirr`). Then there are
  - a subspace `W ≤ M` that is an irreducible (`PlaceComponent.IsIrreducible κ πA W`) and
    admissible (`PlaceComponent.IsAdmissible κ W`) `(𝔤_ℂ, K_∞)`-module;
  - a nonzero complex vector space `Y : Type` with an irreducible (`τ.IsIrreducible`) and
    admissible (`Langlands.IsAdmissible τ`) representation `τ` of `GG(𝔸_f)`;
  - an injective linear map `Ξ : W ⊗ Y → 𝒜_1` with range `M`, such that
    `Ξ ∘ (κ(k)|_W ⊗ 1) = κ(k) ∘ Ξ`, `Ξ ∘ (πA(X)|_W ⊗ 1) = πA(X) ∘ Ξ` and
    `Ξ ∘ (1 ⊗ τ(h)) = σA(h) ∘ Ξ`.

  The module `Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalDecomposition` proves the
  hypotheses `hM0`, `hMs`, `hMf` and `hirr` for each summand of its decomposition
  (`exists_cuspidalDecomposition`).

## Proof

*Local finiteness.* `Φ` intertwines `κ` with right translation on `L²([GG])`
(`cuspidalL2Map_cuspidalKAction`), and `Φ φ` is `K_∞`-finite (`cuspidalL2Map_mem_finite`). The
preimage under `Φ` of the span of the `K_∞`-orbit of `Φ φ` is therefore `κ`-stable, contains
`φ`, and is finite-dimensional because `Φ` is injective.

*Weak continuity.* The orbit `k ↦ κ(k) φ` stays in a finite-dimensional `κ`-stable subspace
`E`. Composed with `Φ`, it is the orbit `k ↦ R(k)(Φ φ)` in `L²`, which is continuous
(`continuous_canonicalL2RightAction_orbit`) and lies in `Φ(E)`. The form `ℓ` restricted to `E`,
transported to `Φ(E)`, is a linear form on a finite-dimensional space and hence continuous.

*Admissibility at level `U`.* Let `U_f` be the preimage of `U` in the finite adelic points of
`GG`. `adelicL2CuspidalJointAdmissibility` gives, for each continuous matrix representation `τ`
of `K_∞` of dimension `m`, a finite-dimensional space `A_τ` of `m`-tuples of vectors of `V`
fixed by `U_f` and transforming under `K_∞` by `τ`. An intertwiner `T` from `τ` into the level
part is sent to the tuple `(Φ(T eᵢ))ᵢ`. This tuple lies in `A_τ`, because `Φ` intertwines the
finite adelic actions (`cuspidalL2Map_finiteAction'`) and the `K_∞`-actions. The assignment is
injective because `Φ` is. Hence the space of intertwiners is finite-dimensional.

*Smoothness.* `exists_isOpen_automorphicCharacterFiniteAction_eq` restricts the Library theorem
`exists_isOpen_automorphicFiniteAction_eq` to `𝒜_1`.

*Factorization.* `σA` commutes with `κ` (`cuspidalKAction_finiteAction`) and with `πA`
(`automorphicCharacterFiniteAction_commute_lie`), and `K_∞` is compact. The results above give
the remaining hypotheses of `exists_tensorFactorization_of_finiteAction`, which yields the
conclusion.
