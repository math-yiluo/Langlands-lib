# The ℓ-adic Swan conductor of an induced representation

Module `Langlands.Correspondence.Laumon.LadicSwanInduction`.

## Statement

`Langlands.Henniart.Laumon.LadicSwanInductionStatement` (universes `uK uΩ uV` of the base
field, the separable closure and the representation carrier). This module states it and does
not prove it.

Data:

* `K`: a nonarchimedean local field of characteristic `p` (`[Fact p.Prime]`, `[CharP K p]`,
  `[IsNonarchimedeanLocalField K]`).
* `Ω`: a separable closure of `K` (`[IsSepClosure K Ω]`).
* `E : IntermediateField K Ω`, finite over `K`, with a local-field realization
  `S : LocalField.TopologicalData K E`. Its topology, valuative relation, valuative extension
  and local-field structure are installed with `letI`.
* `e = ClassFieldTheory.Local.localRamificationFactor K E` and
  `f = ClassFieldTheory.Local.localResidueDegree K E`, the ramification index and residue
  degree of `E/K`.

The statement asserts that some `δ : ℕ` satisfies
`differentIdeal 𝒪[K] S.Integers = maximalIdeal S.Integers ^ δ`, that is, `δ` is the exponent
of the different of `E/K`. For this `δ`, every prime `ℓ` with `(ℓ : 𝓀[K]) ≠ 0`, and every
representation `A : FiniteRepresentation (PadicAlgCl ℓ) (Ω ≃ₐ[E] Ω)` that is continuous
(`IsLadicContinuous`) and whose matrix entries in some basis lie in a finite extension of
`ℚ_ℓ` (`IsLadicDefinedOverFiniteExtension`), it asserts

`ladicSwan id (Ind A) = f · (ladicSwan id A + (δ + 1 − e) · dim A)`

in `ℝ`, where `dim A` is the dimension of `A` over `PadicAlgCl ℓ`. Here
`Ind A = FiniteRepresentation.induceAlong (AlgEquiv.restrictScalarsHom K) _ A` is induced along
the inclusion `Gal(Ω/E) → Gal(Ω/K)`. The left side is Laumon's Swan conductor (`ladicSwan`,
module `Langlands.Correspondence.Laumon.Slopes`) over `K`, for the identity of `Ω ≃ₐ[K] Ω`.
The first term on the right is the Swan conductor over `E` with the realization `S`, for the
identity of `Ω ≃ₐ[E] Ω`; `Ω` is a separable closure of `E` by the instance
`Langlands.FieldTheory.isSepClosure_intermediateField`.

## Supporting results

* `restrictScalarsHom_injective_intermediateField`: `Gal(Ω/E) → Gal(Ω/K)` is injective
  (Mathlib's `AlgEquiv.restrictScalarsHom_injective`, for the tower `K ⊆ E ⊆ Ω`).
* `range_restrictScalarsHom_intermediateField`: its range is `E.fixingSubgroup`.
* `index_range_restrictScalarsHom_intermediateField` (`[IsGalois K Ω]`): the range has index
  `[E : K]`, by `IntermediateField.finrank_eq_fixingSubgroup_index`.
* `finiteIndex_range_restrictScalarsHom_intermediateField` (instance, `[IsGalois K Ω]`,
  `[FiniteDimensional K E]`): the range has finite index, as `induceAlong` requires.
  In the statement `IsGalois K Ω` comes from `IsSepClosure K Ω` through Mathlib's instance
  `IsSepClosure.isGalois`.

## Sources

Serre, *Local Fields* (`serre-1979-local-fields`), VI §2, Proposition 4 and its corollary,
printed pp. 101–102. For a finite Galois extension `L/K` with group `G`, a subextension `K'/K`
with group `H`, and a character `ψ` of `H`, the corollary gives
`f(Ind ψ) = v_K(𝔡_{K'/K}) ψ(1) + f_{K'/K} f(ψ)` for the Artin conductor, where `𝔡_{K'/K}` is the
discriminant. Since the discriminant is the norm of the different, `v_K(𝔡_{K'/K}) = f δ`, so
`a_K(Ind V) = f (a_E(V) + δ dim V)` with `E = K'`.

The Swan conductor is the Artin conductor minus the tame part, `sw(V) = a(V) − (dim V − dim V^I)`
with `I` the inertia group. Here `dim Ind V = e f dim V`, and Mackey's formula gives
`dim (Ind V)^{I_K} = f dim V^{I_E}`. Subtracting gives the Swan formula
`sw_K(Ind V) = f (sw_E(V) + (δ + 1 − e) dim V)` of this statement.

Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil* (`laumon-1987-fourier-weil`), Publ. Math. IHÉS 65 (1987), (2.1.2.2)–(2.1.2.5), p. 152.
For a continuous `ℓ`-adic representation `V` with `ℓ` different from the residue
characteristic, wild inertia acts through a finite quotient ((2.1.2.2)), `V` splits by slopes
((2.1.2.4)), and the Swan conductor is `s(V) = Σ_λ λ · dim V_λ` ((2.1.2.5)). This is the
`ladicSwan` on both sides of the statement. Serre treats representations of finite Galois
groups; the statement transfers his formula to Laumon's Swan conductor of continuous `ℓ`-adic
representations of the absolute Galois groups.

The finite-level formula over a field of positive characteristic is
`Langlands.Ramification.Local.PositiveCharFiniteConductorInductionStatement` (module
`Langlands.LocalFactor.Ramification.LocalConductorInductionStatement`), proved as
`Langlands.Ramification.Local.positiveCharFiniteConductorInduction` (module
`Langlands.LocalFactor.Ramification.LocalConductorInductionProof`). It uses the same `e`, `f` and
different exponent `δ` of `𝒪[K] → S.Integers`.
