# Continuity, finite models and the slope of a character line

For a group `H`, a prime `ℓ` and a homomorphism `χ : H →* Eˣ`, `E = PadicAlgCl ℓ`, the line
`ladicCharacterLine χ` of `Langlands.Correspondence.Laumon.SlopeCalculus` is `E` with `h`
acting by multiplication by `χ h`. This module proves the elementary facts about such lines
needed to compute the slopes of a character of finite order. All declarations are in the
namespace `Langlands.Henniart.Laumon`.

## The line

- `ladicCharacterLine_representation_apply`: `h` acts by `v ↦ χ h • v`;
  `finrank_ladicCharacterLine`: the line has dimension `1`; it is nontrivial (instance);
  `ladicCharacterLine_representation_eq_one`: the kernel of `χ` acts trivially.
- `isLadicContinuous_ladicCharacterLine`: if `H` is a topological group and the kernel of `χ`
  is open, the line is continuous in the sense of
  `Langlands.Henniart.LocalNumerical.IsLadicContinuous` (for the module topology on the
  endomorphisms). The action is locally constant: near `g` it is constant on the open coset
  `g · ker χ`.
- `isLadicDefinedOverFiniteExtension_ladicCharacterLine`: if every value `χ h` lies in an
  intermediate field `L` of `E/ℚ_ℓ` of finite degree, the line is defined over `L` in the
  sense of `IsLadicDefinedOverFiniteExtension`; the witnessing basis is the finite basis of the
  line, in which the matrix of `h` is `χ h`.
- For a subgroup `S` of `H`: if some `σ ∈ S` has `χ σ ≠ 1`, then the `S`-fixed vectors are zero
  (`fixedVectors_ladicCharacterLine_eq_bot`) and the coinvariant kernel, the span of the
  `g v − v` with `g ∈ S`, is the whole line (`coinvariantsKer_ladicCharacterLine_eq_top`:
  `v = σ w − w` for `w = (χ σ − 1)⁻¹ v`). If `S ≤ ker χ`, then the fixed vectors are the whole
  line and the coinvariant kernel is zero (`fixedVectors_ladicCharacterLine_eq_top`,
  `coinvariantsKer_ladicCharacterLine_eq_bot`).

## One break

Let `K` be a nonarchimedean local field with separable closure `Ω` and write `G^v` for the
absolute upper ramification groups `localAbsoluteUpperRamificationGroup K Ω v` and `G^{v+}` for
`upperPlusRamificationGroup K Ω v`, the closure of the union of the `G^w`, `w > v`, of
`Langlands.Correspondence.Laumon.Slopes`.

- `localAbsoluteUpperRamificationGroup_le_upperPlus`: `G^μ ≤ G^{μ'+}` for `μ' < μ`;
  `Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup_le_localWildInertia`: `G^μ` lies in wild inertia
  `localWildInertia K Ω = G^{0+}` for `μ > 0`.
- `upperPlusRamificationGroup_le`: a closed subgroup containing every `G^v`, `v > μ`, contains
  `G^{μ+}`.

For `χ : Gal(Ω/K) →* Eˣ` with closed kernel, nontrivial on `G^μ` for some `μ > 0` and trivial
on every `G^v` with `v > μ`:

- `slopeSummand_ladicCharacterLine_of_break`: the slope-`λ` summand `slopeSummand` of Laumon
  (1987), (2.1.2.4), with the groups acting through the identity, is the whole line for
  `λ = μ` and zero otherwise. The proof follows the definition of `slopeSummand`: for `λ < 0`
  it is zero; for `λ = 0` it is the wild-inertia invariants, zero as `G^μ` lies in wild inertia;
  for `0 < λ < μ` the `G^{λ+}`-invariants are zero as `G^μ ≤ G^{λ+}`; for `λ = μ` the
  `G^{μ+}`-invariants are the whole line, because `G^{μ+} ≤ ker χ` by closedness, and the
  coinvariant kernel of `G^μ` is the whole line; for `λ > μ` the coinvariant kernel of `G^λ` is
  zero.
- `slopeSupport_ladicCharacterLine_of_break`: `slopeSupport` is `{μ}`.
- `ladicSwan_ladicCharacterLine_of_break`: the Swan conductor `ladicSwan = Σ_λ λ · dim V_λ`
  of Laumon (2.1.2.5) is `μ`; the finite sum has the single term `μ · 1`.

This is the rank-one case of Laumon's (2.1.2.5): the Swan conductor of a character is its upper
ramification break.

## Source

- Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, `laumon-1987-fourier-weil`, SHA-256
  `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`, (2.1.2.4)–(2.1.2.5),
  p. 152.

The module imports `Langlands.Correspondence.Laumon.SlopeCalculus`.
