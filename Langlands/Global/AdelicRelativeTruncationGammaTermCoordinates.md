# Relative Iwasawa coordinates for the Levi pairing of a `Γ'` term

Module `Langlands.Global.AdelicRelativeTruncationGammaTermCoordinates`.

After unfolding (module `Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding`), the Levi
pairing of a term of Arthur's `Γ'` expansion is an integral over `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`.
The proof adapts the Iwasawa integration in Arthur's trace-kernel substitution (Arthur 1981,
*The trace formula in invariant form*, §2, pp. 16–17) to the unfolded form pairing. It writes
`m = n b m' k` with `n` in the unipotent radical of `R ∩ M_Q`, `b` in the relative positive split
component, `m'` in the norm-one points of the Levi of `R ∩ M_Q`, and `k` in an Iwasawa compact
subgroup of `M_Q`. Integrating over `n` gives a constant term, and the proof relates the
`b`-points to the positive split component of `P_R`.

## Coordinates on `P(F) \ G(𝔸)¹`

The results in this section hold for every standard parabolic family `fam`, standard index `J`
and compact subgroup `K` with an Iwasawa decomposition for the minimal parabolic. They are
applied to the intrinsic standard family of `M_Q` (Library `intrinsicStandardFamily`). Its compact
subgroup is any Iwasawa compact subgroup of `M_Q`; the intersection `K ∩ M_Q(𝔸)` need not be one.

* `StandardParabolicFamily.shellGroupCoordinates`: the map `((n, (b, m)), k) ↦ n b m k` into
  `G(𝔸)¹` (Library `normOneRelativeParabolicGroupCoordinates`).
* `integral_parabolicQuotient_eq_shellCoordinates`: there is a Haar measure `da` on the relative
  positive split component `B`, the image of a positive multiple of Lebesgue measure under the coroot
  coordinates `relativeSplitCoordinatesEquiv`, with the following property. For every measurable left
  `P(F)`-invariant function `f` on `G(𝔸)¹` that is integrable on `P(F) \ G(𝔸)¹`, the function
  `((n, (b, m)), k) ↦ f(n b m k)` is integrable for the coordinate measure
  `characteristicShellCoordinateMeasure`, and the two integrals agree. That measure is the normalized
  Haar measure on a fundamental domain of `N(F)` in `N(𝔸)`, times `da` with the modular density, times
  Haar measure on a fundamental domain of `M(F)` in `M(𝔸)¹`, times the Haar probability of `K`.
  The proof pulls back `q ↦ f(q.out)` along `characteristicShellCoordinates`, the map to the
  quotient that `relativeCorootIwasawaMeasure` proves is measure-preserving. Left invariance of
  `f` identifies the pullback with `f` evaluated on `shellGroupCoordinates`.
* `shellReorder`, `measurePreserving_shellReorder`, `integral_eq_integral_shellReorder`: reorder the
  coordinates as `((m, k), (b, n))` and integrate over `(b, n)` inside and over `(m, k)` outside
  (Fubini).
* `integral_relativePositive_eq_coroot`: the integral over `B` against `da` with the modular density
  is `c` times the Lebesgue integral in coroot coordinates against the density
  `relativeSplitCoordinateDensity`.

## Intrinsic radicals and split points

For standard indices `I ≤ Q` of a standard parabolic family:

* `setIntegral_intrinsicRadical_eq_constantTerm`: for a continuous function `f` on `G(𝔸)` that is
  left invariant under `P_Q(F)` and `U_Q(𝔸)`, the constant term `f_I(g)` is the integral of
  `n ↦ f(n g)` over a fundamental domain of `U_{I,Q}(F)` in `U_{I,Q}(𝔸)`, `U_{I,Q}` the unipotent
  radical of the parabolic `I ∩ M_Q` of `M_Q`, for the normalized Haar measure (Library
  `intrinsicRadicalConstantTerm` and `normalizedRationalQuotientHaarMeasure_eq_quotientMeasure`).
* `exists_positiveSplitComponent_of_relativePositive`: the image in `G(𝔸)` of a point of the relative
  positive split component of `I ∩ M_Q` is the image of a point of the positive split component of
  `P_I` (Library `intrinsicNestedParabolicHom_positive`).
* `map_intrinsicRadical_mem`: `U_{I,Q}(𝔸)` maps into `U_I(𝔸)` (Library
  `exists_intrinsicRadicalProduct`).
* `relativePositiveDensity_toReal_eq`: the modular density `δ(b)` of the relative coordinates is
  `|δ_{P_I}^{1/2}(x)|^{-2}` for the image `x` in `P_I` of the split point of `b`. The half-moduli of
  `P_I`, `P_Q` and the intrinsic parabolic multiply (Library `nestedIntrinsicHalfModulus`), and the
  half-modulus of `P_Q` is `1` at norm-one points of `M_Q`.

## The integral over the intrinsic radical

`ArthurTruncation.setIntegral_intrinsicRadical_gammaTerm`. Let `R ⊆ Q` be standard parabolic
subgroups of the canonical standard parabolic family, `φ`, `ψ` continuous functions on
`U_Q(𝔸) M_Q(F) \ G(𝔸)` and `z ∈ G(𝔸)`. Integrating
`n ↦ Λ^{T,R} φ(n z) Γ'^Q_R(H_0(n z) − T, X) conj(ψ(n z))` over a fundamental domain of `U_{R,Q}(F)` in
`U_{R,Q}(𝔸)` gives `Λ^{T,R} φ(z) Γ'^Q_R(H_0(z) − T, X) conj(ψ_R(z))`. The first two factors are left
invariant under `U_R(𝔸)` (`relativeTruncation_familyRadical_mul`, `height_familyRadical_mul`), so only
`ψ` is integrated, and its integral is the constant term `ψ_R`.
