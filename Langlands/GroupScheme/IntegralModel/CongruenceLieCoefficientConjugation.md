# Coefficient conjugation of congruence–Lie classes

## Setting

`R` is a domain with fraction field `K`, `G` is a group scheme over
`Spec K` and `M : IntegralModel R K G`. `A` is a local domain with
maximal ideal `𝔪_A` and fraction field `L`, with algebra maps
`R → A → L` and `R → K → L` forming scalar towers. `M_A = M.baseChange A L`
is the model of `baseChanged K L G` with coefficients extended along
`R → A`, and `α : A ≃ₐ[R] A` is an `R`-algebra automorphism. An
automorphism of a local ring is a local homomorphism (a local instance).
It therefore induces `congruenceRingMap α m` on each congruence ring
`A ⧸ 𝔪_A ^ m`. `coefficientConjugateSection` and `coefficientConjugateLie`
are the coefficient conjugations of integral sections and integral Lie
vectors of `M_A` from the modules `ResidueCoefficientComparison` and
`LieCoefficientConjugation`. `congruenceTangentEvaluation` is the
evaluation map from `CongruenceLiePrincipalEvaluation`. For the final two
theorems `G` is affine. The module then declares a local instance
`instIsAffineHomHomSchemeXOverSpecOfBaseChanged_1`, stating that
`baseChanged K L G` is affine over `Spec L`.

## Definition

`coefficientConjugateKernel α n` maps the level-`n` congruence kernel
`(M_A).congruenceKernelAt n` to itself. It sends a kernel point `x` to
`coefficientConjugateSection α x`
(`coefficientConjugateKernel_val`), which lies in the kernel by
`coefficientConjugateSection_mem_congruenceKernelAt`.

## Results

- `coefficientConjugateLie_fst`. For `X ∈ (M_A).LieModule`, the
  dual-number point of `coefficientConjugateLie α X` projected to
  `M.group` is `Spec` of `GeneralLinear.DualNumber.coefficientAlgMap α`
  (apply `α` to both coefficients of `A[ε]`) followed by the projection of
  the dual-number point of `X`.
- `congruenceTangentEquation_coefficientConjugate`. Let `n ≤ m ≤ 2n` be
  positive integers and `a ∈ 𝔪_A ^ n` with `α a = a`. Let `x` be an
  integral section and `X` an integral Lie vector of `M_A`. Suppose
  `Spec (A ⧸ 𝔪_A ^ m) → Spec A` followed by `x` equals
  `Spec (congruenceTangentEvaluation h hm a)` followed by the dual-number
  point of `X`. Then the same equation holds for
  `coefficientConjugateSection α x` and `coefficientConjugateLie α X`.
- `coefficientConjugateSection_mem_congruenceKernelAt`. Coefficient
  conjugation preserves the level-`n` congruence kernel of `M_A`.
- `congruenceLieHom_coefficientConjugate_representatives`. Let `G` be
  affine and `M_A` smooth, and let `σ` be an automorphism of `L` over `K`
  with `ι ∘ α = σ ∘ ι` for `ι = algebraMap A L`. Let `n ≤ m ≤ 2n` and let
  `a` generate `𝔪_A ^ n` with `α a = a`. Let `x`, `x'` be level-`n` kernel
  points with `x' = coefficientConjugateSection α x`. Then there are
  `Y`, `Y'` in `(M_A).lieLatticeAt n` with the following properties.
  `Y'` is the image of `Y` under
  `Lie.baseChangeGaloisEquiv K L G σ`, read through
  `GenericLie.equiv A (baseChanged K L G)`. The congruence–Lie
  homomorphism `(M_A).congruenceLieHom hM h hm` sends `x` and `x'`
  (through `congruenceSubgroupEquiv`) to the classes of `Y` and `Y'`.
- `congruenceLieHom_coefficientConjugateKernel_representatives` is the
  previous theorem with `x' = coefficientConjugateKernel α n x`.

## Proofs

The private lemma `coefficientConjugateSection_fst` gives the analogue of
`coefficientConjugateLie_fst` for sections: the conjugate section
projected to `M.group` is `Spec α` followed by the projection of the
section. It follows from `baseChangeSectionsEquiv_left`.
`coefficientConjugateLie_fst` unfolds the definition through
`Lie.kernelBaseChangeLinearEquiv` and `Lie.affineBaseChangeEquiv_left`.

Two private commuting squares of spectrum maps are used.

- `truncation_aut_square`: `Spec (A ⧸ 𝔪_A ^ m) → Spec A` intertwines
  `Spec α` with `Spec (congruenceRingMap α m)`, by
  `congruenceRingMap_quotient`.
- `evaluation_aut_square`: when `α a = a`, `congruenceTangentEvaluation`
  intertwines `congruenceRingMap α m` with the dual-number map of `α`.
  Both composites send `b + c ε` to the class of `α b + α c · a`, by
  `congruenceTangentEvaluation_apply`.

`congruenceTangentEquation_coefficientConjugate` checks the equation in
the pullback `M_A.group = M.group ×_{Spec R} Spec A` with
`pullback.hom_ext`. On the projection to `M.group`, the two projection
lemmas and the two squares move `Spec α` and the dual-number map across
the equation for `x` and `X`. On the projection to `Spec A`, both sides
equal `Spec (A ⧸ 𝔪_A ^ m) → Spec A`. The left side has this form because a
section is a section of the structure map. The right side does because
`congruenceTangentEvaluation` is an `A`-algebra map and the dual-number
point lies over `Spec A[ε] → Spec A`.

For `coefficientConjugateSection_mem_congruenceKernelAt`, membership in
the kernel means the reduction modulo `𝔪_A ^ n` agrees with that of the
unit. By `baseChangeSectionHom_eq_iff` this is the equality of the two
sections composed with `Spec (A ⧸ 𝔪_A ^ n) → Spec A`, again checked on
the two pullback projections. The unit of `M_A` is the base change of the
unit of `M`, so its projection to `M.group` is `Spec A → Spec R` followed
by the unit of `M`. Since `α` fixes `R`, `Spec α` followed by
`Spec A → Spec R` is `Spec A → Spec R`. With `truncation_aut_square` the
equation for `x` gives the one for its conjugate.

For `congruenceLieHom_coefficientConjugate_representatives`,
`exists_congruenceReduction_eq_tangentPoint_of_span` gives an integral
tangent `X` whose evaluation at `a` is the reduction of `x` modulo
`𝔪_A ^ m`. `congruenceReduction_eq_tangentPoint_iff` turns this into an
equation of scheme morphisms. `congruenceTangentEquation_coefficientConjugate`
transports it to `x'` and `X' = coefficientConjugateLie α X`, and the
criterion turns it back. The representatives are `Y = a • lieMap X` and
`Y' = a • lieMap X'`, and `congruenceLieHom_of_tangentPoint` gives both
classes. For the relation between `Y` and `Y'`, the linear equivalence
`e = GenericLie.equiv A (baseChanged K L G)` sends `a • W` to
`ι(a) • e W`, and `Lie.baseChangeGaloisEquiv K L G σ` is
`σ`-semilinear. Also `σ(ι a) = ι(α a) = ι a` by the hypotheses on `σ` and
`a`. With `lieMap_coefficientConjugateLie` for `lieMap X'` this gives
`Y' = σ(Y)`. The corollary applies the theorem to
`coefficientConjugateKernel α n x`.

## Source

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.

- Proposition A.5.19(3), printed p. 642 (PDF p. 673). For integers
  `2n ≥ m ≥ n > 0` and a flat coefficient algebra `R` with ideal
  `M_R = 𝔪R` it gives an injective group homomorphism (A.5.1)
  `G(M_R^n)/G(M_R^m) → (Lie(G) ⊗ M_R^n)/(Lie(G) ⊗ M_R^m)`. The
  homomorphism is surjective when `(R, M_R)` is local Henselian, and it is
  functorial in `G` and in `R`.
- Remark A.5.20, printed p. 643 (PDF p. 674), computes it. An element of
  the kernel of `G(R/M_R^m) → G(R/M_R^n)` is `e + δ` with `δ` an
  `M_R^n/M_R^m`-valued derivation, and its image is `δ`.

In the Library, `congruenceLieHom` is this map on level-`n` points, before
quotienting by the level-`m` subgroup. The main theorem specializes its
coefficient functoriality to one automorphism `α` of the coefficient ring
of a single base-changed model, with field companion `σ`. It makes the
specialization explicit through representatives. For a generator `a` of
`𝔪_A ^ n` fixed by `α`, the classes of a kernel point and of its conjugate
have representatives related by `σ` in the generic Lie algebra. The
theorem itself is not a statement of the source.

The source uses coefficient functoriality of A.5.19 in these places.

- The proof of Proposition B.10.16, printed p. 694 (PDF p. 725), invokes
  it when it reduces the weakly induced torus comparison to a tamely
  ramified extension over which the torus becomes induced.
- In the proof of Theorem 13.5.1 under condition (2), printed p. 475
  (PDF p. 506), A.5.19 is applied to the model at depth `r₀` at levels
  `r₀ + n` and `r₀ + 2n`. Functoriality for the map from the model at
  depth `s₀ = s − n` then gives the quotient at levels `r₀ + n` and
  `s₀ + n`.
- The statement of Theorem 13.5.1(1), printed p. 474 (PDF p. 505),
  asserts compatibility with unramified algebraic extensions.

One specialization of the present theorem relevant to that compatibility
takes `A` to be the ring of integers of the maximal unramified extension
of a nonarchimedean local field `F`. Then `α` is the automorphism induced
by `σ ∈ Aut(Fᵘʳ/F)` and `a = ϖ^n` for a uniformizer `ϖ` of `F`. As `ϖ`
also generates the maximal ideal of `A`, `a` generates `𝔪_A ^ n`, and
`α a = a`.
