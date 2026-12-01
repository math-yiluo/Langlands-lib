# Betti cohomology of the complex Harris CM Shimura varieties

Module `Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology`.

This module defines the complex points of a level of the Library's CM Shimura varieties of
Harris's signature, the sheaf of `K`-vector spaces attached to an algebraic representation of the
similitude group over a number field `K`, and the Betti cohomology of this sheaf. For an
embedding `K → ℂ` it also gives the representation of the matrix-model real group on the
complexified coefficients, as it enters Matsushima's formula. The file contains definitions, a
continuity theorem for the quotient map and a membership lemma. It proves no comparison
theorem.

## Sources

- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), §1, printed p. 655 (literature id
  `kottwitz-1992-lambda-adic-simple-shimura`; PDF page = printed page − 652): a representation
  `ξ` of `G` on a finite dimensional vector space over a number field `L` gives rise to a local
  system `𝓕` of `L`-vector spaces on `S_K(ℂ)`, whose cohomology `H^i(S_K(ℂ), 𝓕)` carries the
  Hecke action and appears in Matsushima's formula for every embedding of `L` in `ℂ`.
- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies 151, 2001, §III.1, printed p. 92 (literature id
  `harris-taylor-2001-geometry-cohomology-simple-shimura`; PDF page = printed page + 8): the
  complex manifold `X_U(ℂ)` is the disjoint union of `# ker¹(ℚ, G_τ)` copies of
  `G_τ(ℚ) \ (G(𝔸^∞)/U × G_τ(ℝ)/U_τ)`, with the action of `G(𝔸^∞)` by right translation.

## Setting

The variables are those of the Library's Harris CM tower
(`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`): a central simple unitary datum
`D : CentralSimpleUnitaryData E F A n` over a CM field `F` with totally real subfield `E`,
Harris signature charts `C`, a level `U : SmallCMLevel D`, a number field `K`, a finite
dimensional `K`-vector space `W` and an algebraic representation
`ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W` of `G_K = G ×_ℚ K`, where
`G` is the similitude group of `D.rationalInvolution`.

## Definitions

### `cmHarrisComplexPoints`, `cmHarrisComplexProjection`

The levels of `SmallCMLevel D` are compact open subgroups of the opposite group
`G(𝔸_f)ᵐᵒᵖ`. `CompactOpenLevel.inverseOpposite` turns such a level into the compact open
subgroup `{g | (g⁻¹)ᵒᵖ ∈ U}` of `G(𝔸_f)`. As `U` is a subgroup, this is the subgroup of
`G(𝔸_f)` underlying `U`; below it is also written `U`.

`cmHarrisComplexPoints D C U` is the object of the Library's tower `C.tower` at this subgroup:
the topological space

`Sh_U(ℂ) = G(ℚ) \ (X × G(𝔸_f)) / U`,

the quotient of `X × G(𝔸_f)` (with `X = C.Domain`) by the relation
`(x, g) ~ (γ x, γ g k)` for `γ ∈ G(ℚ)`, `k ∈ U` (`LevelSpace`, `levelSetoid`), with the
quotient topology. Here `X = C.Domain` is the Library's quotient of the matrix-model real
group by the stabilizer of the distinguished homomorphism `h` (`StandardArchimedeanDomain`),
`G(ℚ)` acts on `X` through the charts (`C.rationalMap`) and on `G(𝔸_f)` through the diagonal
inclusion `finiteAdelicDiagonal`. Since `G(ℚ)` acts on the left and `U` on the right,
`Sh_U(ℂ)` is a double quotient `G(ℚ) \ (X × G(𝔸_f)/U)` of the shape of each copy in
Harris–Taylor's formula, with `X` in the role of `G_τ(ℝ)/U_τ`. The module does not prove that
the complex points of the scheme representing the moduli problem are a disjoint union of
copies of `Sh_U(ℂ)`.

`cmHarrisComplexProjection D C U : X × G(𝔸_f) → Sh_U(ℂ)` is the quotient map
`(x, g) ↦ [x, g]` (`LevelSpace.mk`); `continuous_cmHarrisComplexProjection` proves it is
continuous.

### `cmHarrisRationalAction`

`cmHarrisRationalAction D ρ : G(ℚ) →* (W ≃ₗ[K] W)` is `γ ↦ ρ(γ)`: the diagonal inclusion
`G(ℚ) → G(K)` (`diagonalPoints K`) followed by the action of `G_K(K)` on `W`
(`AlgebraicRepresentation.rationalAction`).

### `cmHarrisLocalSections`, `cmHarrisLocalSystemPresheaf`

For a subset `V ⊆ Sh_U(ℂ)` with preimage `Ṽ ⊆ X × G(𝔸_f)`,
`cmHarrisLocalSections D C ρ U V` is the `K`-subspace of functions `f : Ṽ → W` such that

1. `f` is locally constant, and
2. `f(γ x, γ g k) = ρ(γ) f(x, g)` whenever `γ ∈ G(ℚ)`, `k ∈ U` and both `(x, g)` and
   `(γ x, γ g k)` lie in `Ṽ`.

`mem_cmHarrisLocalSections` restates this membership. `cmHarrisLocalSectionsRestrict` is
restriction of functions along `Ṽ' ⊆ Ṽ` for `V' ⊆ V`, and `cmHarrisLocalSystemPresheaf` is the
presheaf `V ↦ cmHarrisLocalSections V` of `K`-vector spaces on the open sets of `Sh_U(ℂ)` with
these restriction maps.

This is the classical sheaf of sections of the local system
`G(ℚ) \ (X × G(𝔸_f)/U × W)` over `Sh_U(ℂ)`, with `W` discrete and `G(ℚ)` acting on `W`
through `ρ`. Taking `(γ x, γ g k) = (x, g)` in the second condition shows that the value of
every section at `(x, g)` is fixed by the stabilizer
`Γ_{x,g} = {γ ∈ G(ℚ) | γ x = x, g⁻¹ γ g ∈ U}`. Classically, since `G(ℚ)` acts properly
discontinuously on `X × G(𝔸_f)/U`, the stalk at `[x, g]` is the subspace `W^{Γ_{x,g}}`; when
these stabilizers act trivially on `W`, for instance when they are trivial, the sheaf is locally
constant with stalk `W`, the local system of Kottwitz, printed p. 655. The module does not prove
local constancy or the description of the stalks in Lean.

### `cmHarrisLocalSystem`

`cmHarrisLocalSystem D C ρ U : TopCat.Sheaf (ModuleCat K) Sh_U(ℂ)` is the sheafification
(`presheafToSheaf` for the Grothendieck topology of open covers) of
`cmHarrisLocalSystemPresheaf`. The presheaf already satisfies the sheaf condition: the
preimage of an open cover of `V` is an open cover of `Ṽ` because the quotient map is continuous,
local constancy is a local condition, and two points of `Ṽ` related by some `(γ, k)` map to the
same point of `Sh_U(ℂ)`, hence lie in the preimage of one member of the cover, where the
equivariance of the glued function is that of the given section. So sheafification changes
the presheaf only up to the canonical isomorphism. The module does not prove the sheaf
condition in Lean; the sheafification provides an object of the sheaf category without it.

### `cmHarrisBettiCohomology`

`cmHarrisBettiCohomology D C ρ U i` is the `K`-vector space

`H^i(Sh_U(ℂ), 𝒲) = (ordinaryCohomology Sh_U(ℂ) K i).obj (cmHarrisLocalSystem D C ρ U)`,

the `i`-th right derived functor of global sections on sheaves of `K`-modules on `Sh_U(ℂ)`
(`Langlands.Cohomology.TopologicalDerivedSections.ordinaryCohomology`), applied to `𝒲`. This
is the Betti cohomology `H^i(S_K(ℂ), 𝓕)` of Kottwitz, printed p. 655, for the local system of
`ρ` itself.

### `cmHarrisRealCoefficientMap`, `cmHarrisRealCoefficientRep`

Let `ℂ` be a `K`-algebra, that is, fix an embedding `ι : K → ℂ`. Write `G(ℝ)` for the
matrix-model real group of the charts, the similitude group
`(harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).similitudes` of the Library's module
`Langlands.Shimura.Unitary.Domain`. It is the target of the Library's
`C.realSimilitudesEquiv D.totallyRealBasis` (`Langlands.Shimura.Unitary.RealSplitting`).
`cmHarrisRealCoefficientMap D C : G(ℝ) →* G_K(ℂ)` is the composite of

1. the inverse of `C.realSimilitudesEquiv D.totallyRealBasis`, which identifies the
   matrix-model group with the real points of the similitude group of
   `D.rationalInvolution`;
2. `pointsMap` along the inclusion `ℝ → ℂ`, from the real to the complex points of this
   similitude group;
3. `baseChangeTowerSimilitudes K ℂ`, the identification of `G(ℂ) = (ℂ ⊗_ℚ A)`-similitudes
   with `G_K(ℂ) = (ℂ ⊗_K (K ⊗_ℚ A))`-similitudes, where `ℂ` is a `K`-algebra through `ι`.

`cmHarrisRealCoefficientRep D C ρ : Representation ℂ G(ℝ) (ℂ ⊗_K W)` is the action
`g ↦ ρ_ℂ(cmHarrisRealCoefficientMap g)`, with `ρ_ℂ = ρ.act ℂ` the action of `G_K(ℂ)` on
`ℂ ⊗_K W`. This is the representation `ξ_ℂ = ξ ⊗_L ℂ` of `G(ℝ)` that enters Matsushima's
formula (Kottwitz, printed p. 655) for the embedding `ι`: restricted to `K_∞` and with its
complexified differential, it is the coefficient system `ξ_ℂ` in the relative Lie algebra
cohomology `H^i(𝔤, K_∞; π_∞ ⊗ ξ_ℂ)`. The module defines only the group action; it does not
define the relative Lie algebra cohomology.

## Imports

The module imports Mathlib's sheafification, filtered colimits of modules, limits of sheaves,
the Grothendieck axioms for sheaf categories and locally constant functions, and the Library's
`Langlands.Cohomology.TopologicalDerivedSections` (`ordinaryCohomology`),
`Langlands.Shimura.PEL.HarrisTaylorCMCoefficientReduction` (the Harris CM tower, its levels and
`CompactOpenLevel.inverseOpposite`) and `Langlands.Shimura.Unitary.RealSplitting`
(`realSimilitudesEquiv`).
