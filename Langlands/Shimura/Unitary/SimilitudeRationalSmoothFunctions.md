# Smooth `GG(ℚ)`-invariant functions on `GG(ℝ) × GG(𝔸_f)`

The module `Langlands.Shimura.Unitary.SimilitudeRationalSmoothFunctions` defines, in the
namespace `Langlands.Shimura.CentralSimpleUnitaryData`, the space of smooth functions on
`GG(ℚ) \ GG(𝔸)` for the Harris similitude group `GG` of `D.rationalInvolution`, with its actions
of `𝔤_ℂ`, of `K∞` and of `GG(𝔸_f)`, and the subspaces of a fixed central character. It contains
definitions and the elementary lemmas they need; every proof is a direct computation from the
definitions in `SimilitudeAdelicSmoothFunctions`, `SimilitudeAutomorphicForms` and
`SimilitudeAutomorphicCharacter`.

## The space and its actions

Let `D` be a central simple unitary datum and `C` Harris signature charts for it, with
`K∞ = D.archimedeanCentralizer C` and `𝔤_ℂ = D.complexLieAlgebra`.

- `D.rationalSmoothFunctions : Submodule ℂ (D.AdelicPoints → ℂ)` is the image of
  `D.rationalInvariants` under the inclusion of `D.smoothFunctions`: the complex functions `φ`
  on `GG(ℝ) × GG(𝔸_f)` with `x ↦ φ(x, y)` smooth on `GG(ℝ)` for every `y ∈ GG(𝔸_f)` and
  `φ(γ p) = φ(p)` for `γ ∈ GG(ℚ)` embedded diagonally (`mem_rationalSmoothFunctions_iff`).
  No condition is imposed in the finite adelic variable; the vectors fixed by a compact open
  subgroup of `GG(𝔸_f)` are locally constant in it. `rationalToSmooth` is the injective linear
  map into `D.smoothFunctions`.
- `rationalOperator T hT` restricts an endomorphism `T` of `D.smoothFunctions` that preserves
  `D.rationalInvariants` to this space.
- `D.rationalLie C : 𝔤_ℂ →ₗ⁅ℂ⁆ Module.End ℂ D.rationalSmoothFunctions` is the action by the right
  derivatives `R(x)` of `D.smoothLie` (`rationalLinear` is the underlying linear map),
  `D.rationalKAction C` the representation of
  `K∞` by right translation, and `D.rationalFiniteAction` the representation of `GG(𝔸_f)` by right
  translation.
- `rationalKAction_rationalLie`: `k R(x) = R(Ad(k) x) k` for `k ∈ K∞`, with `Ad` the adjoint
  action of the Harish-Chandra pair `D.archimedeanPair C`;
  `rationalFiniteAction_rationalLie` and `rationalFiniteAction_rationalKAction`: the action of
  `GG(𝔸_f)` commutes with the other two.

Automorphic forms (`D.automorphicForms C`) are smooth `GG(ℚ)`-invariant functions
(`automorphicForms_le_rationalSmoothFunctions`), and the inclusion `automorphicToRational` is
injective and intertwines the three actions (`automorphicToRational_automorphicKAction`,
`automorphicToRational_automorphicLie`, `automorphicToRational_automorphicFiniteAction`).

## Central character spaces

Let `z : Z →* K∞` be a homomorphism from a group `Z` whose image commutes with `K∞` (`hz`) and
acts trivially on `𝔤_ℂ` by the adjoint action (`had`), and let `χ : Z →* ℂˣ`; the positive real
scalars `D.positiveRealScalarStabilizer C` are the case used for Shimura varieties.

- `rationalCharacterFunctions C z χ` is the subspace `characterVectors` of the functions `φ`
  with `φ(p z(a)) = χ(a) φ(p)` for all `a ∈ Z`, and `rationalCharacterKAction`,
  `rationalCharacterLieAction`, `rationalCharacterFiniteAction` are the restrictions of the three
  actions to it (through `characterVectorsGroupAction` and `characterVectorsLieAction`); the
  action of `GG(𝔸_f)` still commutes with the other two
  (`rationalCharacterFiniteAction_commute_k`, `rationalCharacterFiniteAction_commute_lie`).
- `automorphicToRationalCharacter C z χ` maps the automorphic forms of central character `χ`
  (`automorphicCharacterForms`) into `rationalCharacterFunctions C z χ`; it is injective and
  intertwines the actions of `GG(𝔸_f)`, `K∞` and `𝔤_ℂ`
  (`automorphicToRationalCharacter_finiteAction`, `_kAction`, `_lieAction`).

## Origin

The space `C^∞(GG(ℚ) \ GG(𝔸))` of functions smooth in the archimedean variable is a
`(𝔤_ℂ, K∞) × GG(𝔸_f)`-module containing the automorphic forms. Fix a compact open level `K_f`
and write `X = GG(ℝ)/K∞`. The `K_f`-fixed vectors, tensored with the complexified coefficient
space `W_ℂ` and with `𝔤_ℂ` and `K∞` acting diagonally, form a module whose relative Lie algebra
cochains are the `GG(ℚ)`-invariant `W_ℂ`-valued differential forms on `X × GG(𝔸_f)/K_f`. This is
derived from Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, 2nd ed., Proposition VII.2.5 and Corollary VII.2.7 (printed pp. 141–142),
which pull forms back to the group and twist the coefficients by `ρ(x)⁻¹`. As in the proof of
Theorem VII.2.2 (printed p. 140), these invariant forms compute the cohomology of the double
quotient `GG(ℚ) \ (X × GG(𝔸_f)/K_f)` with coefficients in the sheaf of `GG(ℚ)`-equivariant
locally constant `W_ℂ`-valued functions. The stalk of that sheaf at a point is the subspace of
`W_ℂ` fixed by the point's stabilizer, which can vary from point to point. At sufficiently small
levels, where `GG(ℚ)` acts freely, this sheaf is the local system associated to `W_ℂ`. The
module defines the function space and its actions at every level; it does not state any of these
comparisons.
