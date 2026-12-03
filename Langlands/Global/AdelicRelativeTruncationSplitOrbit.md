# Relative truncation along the positive split component

Module `Langlands.Global.AdelicRelativeTruncationSplitOrbit`.

Let `R ⊆ Q` be standard parabolic subgroups of the canonical standard parabolic family
`StandardParabolicFamily.ofMaximalSplitTorus` (`Δ_0^R = SR ⊆ SQ = Δ_0^Q`), `A_R` the positive
split component of `P_R` (`positiveSplitComponent`), and `φ` a continuous function on
`U_Q(𝔸) M_Q(F) \ G(𝔸)`. The module shows that if the constant term `φ_R` is a finite sum of
functions `f_j` with polynomial orbits `f_j(a y) = a^{λ_j} p_{j,y}(log a)` (`HasPolynomialOrbit`,
degree at most `n`), then for every `y ∈ G(𝔸)` the function `a ↦ Λ^{T,R} φ(a y)` on `A_R` lies in
one finite-dimensional space of exponential polynomials, independent of `y`. This orbit expansion
supplies the split-coordinate integrand for the Levi form pairing leading to Lapid 2011, formula
(11), p. 321. The calculation adapts the split integration for the trace kernel in Arthur 1981,
*The trace formula in invariant form*, §2, pp. 16–17.

## The space of orbits

* `conj_parameterPower`: `conj(x^λ) = x^{λ̄}` (`parameterConj`).
* `inv_norm_halfModulus_sq`: `|x^{ρ_P}|^{-2} = x^{−2ρ_P}`; the half-modulus is a positive real number.

* `StandardParabolicFamily.splitOrbitMap R λ` sends a function `p` on `𝔞_R` to
  `a ↦ a^λ p(log a)` on `A_R`.
* `StandardParabolicFamily.splitOrbitSpace R λ n` is the span of the images of the polynomial
  functions of degree at most `n` under `splitOrbitMap R (λ j)`, `j < k`;
  `finiteDimensional_splitOrbitSpace` shows it is finite-dimensional.
* `exists_eq_sum_splitOrbitMap_of_mem`: every function in the space is `∑_j a^{λ_j} p_j(log a)` with
  polynomials `p_j` of degree at most `n` (induction over the supremum of submodules).
* `exists_eq_splitOrbitMap_of_hasPolynomialOrbit` and `sum_mem_splitOrbitSpace`: functions with
  polynomial orbits, and their sums, have their `A_R`-orbits in the space.
* `constantTerm_mem_splitOrbitSpace`: for `S ≤ R` and `g` invariant under `U_R(𝔸)` with integrable
  constant term along `S` (`radicalIntegrableSubmodule`), if `g = ∑_j f_j` then
  `a ↦ g_S(a z)` lies in the space. The proof writes `g_S(a z)` as the integral over
  `U_S(F) \ U_S(𝔸)` of `g(a n z)` (Library `constantTerm_unnormalizedAction_of_radicalInvariant`)
  and applies the Library lemma `InductionStages.integral_mem`: an integral of functions in a
  finite-dimensional space lies in that space.

## Points of the split component

* `exists_torus_of_positiveSplitComponent`: every `a ∈ A_R` is the image of a point `t` of the
  maximal split torus whose logarithm is the functional of a real cocharacter `v ∈ 𝔞_R`
  (Library `standardLeviCentralDirections`).
* `exists_radical_mul_splitComponent`: for `x ∈ P_R(𝔸)` and `a ∈ A_R`, `x a y = u a x y` with
  `u ∈ U_R(𝔸)` (Library `commutator_mem_radical_of_splitComponent`).
* `height_torus_mul`, `height_torus_mem_rootAnnihilator`, `height_torus_eq`: for a torus point `t`,
  `H_0(t x) = H_0(t) + H_0(x)`; if `log t` is the functional of `v`, then `H_0(t) = v`, so
  `H_0(t) ∈ 𝔞_R` when `v ∈ 𝔞_R`. The proof of `height_torus_eq` compares the two sides on every
  character (Library `eval_height_torus`) and uses the perfect pairing of `𝔞_0` with its dual.

## The relative truncation

* `characterLog_eq_toCharacterDual_height`: the logarithm of a point `a` of `P_J` is the image of
  `H_0(a)` in `Hom(X(P_J), ℝ)` (Library `toCharacterDual_height` and `IsIwasawaCompact.height_map`).
* `constantTerm_eq_familyConstantTerm` and `mem_range_familyParabolic` relate the constant terms
  and rational parabolic subgroups `Standard.parabolicHom i ν S` used by `relativeTruncation` to
  those of the canonical family.
* `height_familyRadical_mul`: `H_0` is invariant under left multiplication by `U_R(𝔸)`.
* `tauHat_add_of_mem_rootAnnihilator`: `τ̂_{P_1}^{P_2}(v + H) = τ̂_{P_1}^{P_2}(H)` for `v ∈ 𝔞_{P_2}`.
* `relativeTruncation_term_splitComponent`: for `S ⊆ R`, `δ ∈ R(F)` and `a ∈ A_R`,
  `φ_S(δ a y) τ̂_S^R(H_0(δ a y) − T) = φ_S(a δ y) τ̂_S^R(H_0(δ y) − T)`. The point `a` is moved past
  `δ` at the cost of a factor in `U_R(𝔸) ⊆ U_S(𝔸)`, which `φ_S` and `H_0` ignore, and
  `H_0(a)` drops out of `τ̂_S^R` because it lies in `𝔞_R`.
* `relativeTruncation_mem_splitOrbitSpace`: **if `φ_R = ∑_j f_j` with polynomial orbits under
  `A_R`, then `a ↦ Λ^{T,R} φ(a y)` lies in `splitOrbitSpace R λ n` for every `y`.** In the sum
  over `S ⊆ R` defining `Λ^{T,R}`, the preceding lemma writes each coset summand as
  `a ↦ τ̂_S^R(H_0(δ y) − T) · φ_S(a δ y)`. The support of this cutoff gives a fixed finite set
  of coset indices `δ ∈ S(F) \ R(F)` as `a` varies (Library `relative_tauHat_finite`). Here
  `φ_S = (φ_R)_S` (Library
  `constantTerm_constantTerm_of_le_of_rationalParabolicInvariant`), so
  `constantTerm_mem_splitOrbitSpace` applies.
* `relativeTruncation_familyRadical_mul`: `Λ^{T,R} φ` is left invariant under `U_R(𝔸)`. For
  `δ ∈ R(F)` and `u ∈ U_R(𝔸)`, `δ u = (δ u δ^{-1}) δ` with `δ u δ^{-1} ∈ U_R(𝔸) ⊆ U_S(𝔸)` (Library
  `conj_mem_adelicPoints_range`), and both `φ_S` and `H_0` are invariant under it.

* `relativeTruncation_mul_conj_constantTerm_expansion`: if moreover `ψ_R = ∑_{j'} f'_{j'}` with polynomial
  orbits, then for every `y` there are polynomials `p_j`, `q_{j'}` of degree at most `n` with
  `Λ^{T,R} φ(a y) conj(ψ_R(a y)) a^{−2ρ_R} = ∑_{j,j'} a^{λ_j + λ̄'_{j'} − 2ρ_R} p_j(log a) conj(q_{j'}(log a))`
  for all `a ∈ A_R`. Multiplying the two orbit expansions with the modular density `a^{−2ρ_R}`
  gives this identity for the Levi form pairing. Arthur's Iwasawa integral for the trace kernel
  (1981, §2, pp. 16–17) provides the model for using that density.

The helper `fun_sum_mem` says that a pointwise finite sum of functions in a submodule lies in the
submodule.
