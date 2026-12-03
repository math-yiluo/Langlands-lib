# The integral over the relative split component of a `Γ'` term

Module `Langlands.Global.AdelicRelativeTruncationGammaTermSplitIntegral`.

Let `R ⊆ Q` be standard parabolic subgroups of the canonical standard parabolic family
`𝓕 = StandardParabolicFamily.ofMaximalSplitTorus` (`Δ_0^R = SR ⊆ SQ = Δ_0^Q`). The relative Iwasawa
coordinates of `M_Q` adapted to `R ∩ M_Q` (module `Langlands.Global.AdelicRelativeTruncationGammaTermCoordinates`)
integrate over the relative positive split component in the coroot coordinates of the intrinsic family
of `M_Q` (Library `relativeSplitCoordinatesEquiv`, `relativeSplitVector`). This module identifies these
coordinates with the coordinates `splitCoordinateVector` of the cone integral (module
`Langlands.Global.AdelicRelativeTruncationGammaTermConeFit`). The split integral is polynomial
exponential in `X` by a polynomial-weight version of Arthur's transform (1981,
*The trace formula in invariant form*, §2, Lemma 2.2, pp. 15–16).

## Coordinates

* `StandardParabolicFamily.mem_relativeSimpleRoots_iff`: the relative simple roots of a standard index
  `J` are the simple roots outside `J`.
* `mem_intrinsic_relativeSimpleRoots_iff`, `intrinsicRelativeSimpleRootsEquiv`: the relative simple roots
  of the index of `R ∩ M_Q` in the intrinsic family of `M_Q` are the roots of `SQ ∖ SR`. The simple roots
  of `M_Q` are those in `SQ` (Library `intrinsicStandardRootData`).
* `relativeSplitVector_intrinsic_eq`: **the relative split vector of the intrinsic family is
  `splitCoordinateVector`.** The two use the projected coroots `(β^∨)_R` of `M_Q` and of `G`, for the
  coroots of the intrinsic family and of `D` respectively. These agree, since `M_Q` and `G` share the maximal split torus (Library
  `nestedProjectedCoroots`). The coordinates are transported along `Equiv.piCongrLeft`.
* `relativeSplitPoint_spec`: for `x ∈ ℝ^{SQ ∖ SR}`, the image `ι(b(x))` in `G(𝔸)` of the split point is
  the image of a point `a` of the positive split component `A_R` of `P_R`. Moreover
  `H_0(a) = v(x)` and `H_0(a y) = v(x) + H_0(y)` for all `y`, and the modular density of the relative
  coordinates at `x` is `a^{−2ρ_R}`. The point `a` is the image of the relative parabolic split point
  under the nested parabolic map (Library `intrinsicNestedParabolicHom_positive`). The heights come from
  a torus point representing `ι(b(x))` (Library `exists_torusPoint_relativeSplitAdelicPoint`). The density
  is `relativePositiveDensity_toReal_eq` combined with `inv_norm_halfModulus_sq`.

## The integral

* `polynomialFunctions_conj`: complex conjugates of polynomial functions of degree at most `n` have
  degree at most `n`.
* `splitIntegral_isPolyExpWithin` assumes that `φ` is continuous and left invariant under
  `Q(F) U_Q(𝔸)`. The given decompositions are `φ_R = ∑_{j < k} f_j` and
  `ψ_R = ∑_{j' < k'} f'_{j'}`, where both families of summands have polynomial orbits of
  degree at most `n`, with exponents `λ_j` and `λ'_{j'}`, respectively. Fix `y ∈ G(𝔸)`. **The function
  `X ↦ ∫ δ(x) Λ^{T,R} φ(ι(b(x)) y) Γ'^Q_R(H_0(ι(b(x)) y) − T, X) conj(ψ_R(ι(b(x)) y)) dx`
  lies in `PE_{≤ k k' 2^{|SQ ∖ SR|} (2n + 1)}`. Its exponents are the forms
  `relativeGammaTermExponent SQ SR' R λ_j λ'_{j'}` with `SR ⊆ SR' ⊆ SQ`.** By `relativeSplitPoint_spec` and
  the expansion `relativeTruncation_mul_conj_constantTerm_expansion`, the integrand is
  `∑_{j,j'} e^{Λ_{jj'}(v(x))} P_{jj'}(x) Γ'^Q_R(v(x) + Z, X)`. Here `Z = H_0(y) − T` and
  `Λ_{jj'} = ⟨λ_j + λ̄'_{j'} − 2ρ_R, (·)_R⟩`. The polynomial `P_{jj'}(x) = p_j(v(x)_R) conj(q_{j'}(v(x)_R))`
  has degree at most `2n`. Here `a^μ = e^{⟨μ, log a⟩}` and `log a = H_0(a)_R` (`characterLog_eq_toCharacterDual_height`).
  Each summand is integrable (`gammaTerm_integrable`), so the integral is the sum of the integrals. Each of
  these is polynomial exponential with the stated exponents
  (`gammaTerm_integral_isPolyExpWithin_levelProjection`, with `R' ⊇ R` given by `SR ∪ S`), and
  `IsPolyExpWithin.finset_sum` adds them.

The assembly lemma `leviIntegral_mem_polyExpSpace` in
`Langlands.Global.AdelicRelativeTruncationGammaTermAssembly` assumes continuity of both forms
in the calculation with integration over the unipotent radical.
