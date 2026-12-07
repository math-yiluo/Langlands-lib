# Transfer of presentations along Levi quotients

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationTransfer`.

Notation as in module `LeviQuotientKernel`: `F` is `ℝ` or `ℂ` (any `RCLike` field with a Haar
measure `μ`), `B` a block shape of `N` with blocks `π`, `π̃` blocks of the singleton shape
`singletons N` consisting of character blocks, `s̃ = singletonParameter B s` the refinement of a
parameter `s`, and `σ̃ = singletonPermutation B σ` the refinement of a permutation `σ` of the
blocks (module `TransferCombinatorics`). `Q = leviDistributionTransform B D c ν` and `Q'` is the
Levi product transform of the permuted shape `σB` for the data `i ↦ (D, c, ν)(σ⁻¹ i)`.

## Main statements

- `IsLeviQuotient.toLinearMap_shift'`: the statement `toLinearMap_shift` (module
  `LeviQuotientShift`: the Levi quotient carries the Borel flat shifts of the principal series to
  the block flat shifts of `I(π, ·)`) for parameters of the principal series given only up to
  equality with `s̃`, `t̃`.
- `exists_unnormalizedPresentation_of_leviQuotient μ B σ hQ hQ' χ̃ … χ̃' … P hP hmaj`. Hypotheses:
  - `hQ : IsLeviQuotient B π π̃ D c ν`: `Q` maps `I(π̃, s̃)_K` onto `I(π, s)_K` for every `s`;
  - `hQ' : IsLeviQuotient (σB) (σπ) (σ̃π̃) (D∘σ⁻¹) (c∘σ⁻¹) (ν∘σ⁻¹)`: `Q'` maps `I(σ̃π̃, ũ)_K`
    onto `I(σπ, u)_K` for every parameter `u` of `σB`;
  - `χ̃`, `χ̃'` describe `π̃` and `σ̃π̃` as character blocks;
  - `P` is a meromorphic family of maps `I(π̃, t) → I(σ̃π̃, σ̃t)` with
    `hP : IsUnnormalizedPresentation μ σ̃ π̃ P`;
  - `hmaj` is the integrability of the intertwining integrands of the Levi majorants, as in
    `leviQuotient_kernel`.

  Conclusion: there is a presentation `P'` of `M(σ, π, ·)`
  (`IsUnnormalizedPresentation μ σ π P'`) whose denominator is `s ↦ den(s̃)`.

## Proof

Write `Q_s : I(π̃, s̃)_K → I(π, s)_K` and `Q'_s : I(σ̃π̃, σ̃s̃)_K → I(σπ, σs)_K` for the two Levi
quotients (`IsLeviQuotient.toLinearMap`; the parameters match by
`permutedParameter_singletonParameter`), and `A(s) = Q'_s ∘ num(s̃)`.

Numerators. By `leviQuotient_kernel`, `A(s)` vanishes on the kernel of `Q_s`. `Q_s` is surjective
(`toLinearMap_surjective`); choose a linear right inverse `S_s`
(`LinearMap.exists_rightInverse_of_surjective`) and put `num'(s) = A(s) ∘ S_s`. Then
`num'(s) ∘ Q_s = A(s)`, since `S_s(Q_s f) - f` lies in the kernel of `Q_s`. `num'(s)` commutes
with `K` and with the right derivatives `R(1 ⊗ X)`: for `v = Q_s f`, these operators commute with
`Q_s` (`toLinearMap_inducedRep`, `toLinearMap_inducedLie`), with `num(s̃)` (a map of
`(𝔤, K)`-modules) and with `Q'_s`. By `mem_coefficientIntertwiners_of_real` (module
`PrincipalSeriesContinuation`), `num'(s)` is a map of `(𝔤, K)`-modules.

Denominator. `den'(s) = den(s̃)` is entire, since `s ↦ s̃` is linear. It does not vanish on the
cone of `σ` for the constant `c₂` of `hP`: that cone is nonempty (`inversionCone_nonempty`) and
`s̃` lies in the cone of `σ̃` (`singletonParameter_cone`).

Chart numerator. Choose a linear left inverse `L` of the compact picture
`compactRestriction` on `I(π, 0)_K` (it is injective, `compactRestriction_injective`;
`LinearMap.exists_leftInverse_of_injective`) and put

`chartNumerator'(t) = compactRestriction ∘ num'(t) ∘ shift 0 t ∘ L`,

with `shift 0 t f = h_t f` the block flat identification (`IsLeviQuotient.shift`). Chart property:
for `f ∈ I(π, t)_K`, the compact picture of `shift t 0 f` is that of `f`
(`compactRestriction_shift`), so `L(compactRestriction f) = shift t 0 f`, and
`shift 0 t ∘ shift t 0` is the identity (`shift_shift`, `shift_self`).

Entire coefficients. Fix a compact picture `φ`, `k ∈ K` and `m` in the Levi of `σB`. Choose
`f₀ ∈ I(π̃, 0)_K` with `Q_0 f₀ = L φ`. Since `Q` intertwines the flat shifts
(`toLinearMap_shift`), `shift 0 t (L φ) = Q_t(shift 0̃ t̃ f₀)` with the Borel flat shift on the
right, so `num'(t)(shift 0 t (L φ)) = Q'_t(num(t̃)(shift 0̃ t̃ f₀))`. The `landing` of module
`LeviLanding` is `landing 0̃ t̃ f₀ = shift σ̃t̃ 0 (num(t̃)(shift 0̃ t̃ f₀))`, and `Q'` intertwines
the flat shifts as well (`toLinearMap_shift'`). Because shifts do not change compact pictures,
`chartNumerator'(t) φ (k, m) = Λ(landing 0̃ t̃ f₀)` for the linear functional
`Λ(G) = compactRestriction(Q'_0 G)(k, m)` on `I(σ̃π̃, 0)_K`. This is entire in `t` by
`differentiable_landing` composed with `t ↦ t̃`.

Values on the cone. Let `c₁` be the constant of `hmaj` for a bound `L` on the lengths of the
reordered words `leviWord B (fun i => D i (j i))`, and take `max c₁ c₂`. For `s` in that cone,
`den(s̃) ≠ 0` and `value(s̃)` is the intertwining integral for `σ̃`, which equals the one for `σ`
(`weylRepresentative_singletonPermutation`, `integral_inversionRadical_singletonPermutation`). For
`f = Q_s f'`, `leviDistributionTransform_intertwining` (module `LeviTransformExchange`) gives the
integrability of `x ↦ f(w_σ⁻¹ n(x) g)` and
`∫ f(w_σ⁻¹ n(x) g) dx = Q'(value(s̃) f')(g) = den(s̃)⁻¹ Q'(num(s̃) f')(g)`
(`leviDistributionTransform_smul`), and `den(s̃)⁻¹ Q'_s(num(s̃) f') = den'(s)⁻¹ num'(s) f`, the
value of `P'` at `s` applied to `f`.
