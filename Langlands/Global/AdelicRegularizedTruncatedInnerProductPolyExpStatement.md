# Regularized inner products of truncated forms are polynomial exponential in `T`

Module `Langlands.Global.AdelicRegularizedTruncatedInnerProductPolyExpStatement`, namespace
`Langlands.Global`. It states one proposition, `RegularizedTruncatedInnerProductPolyExpStatement`,
and proves nothing. Imports:

- `Langlands.Global.AdelicRegularizedTruncatedInnerProduct`, for the values of the meromorphic
  continuation `HasRegularizedTruncatedInnerProduct` and the regularized value
  `regularizedTruncatedInnerProduct` (namespace `Langlands.Global.ArthurTruncation`);
- `Langlands.Global.AdelicTruncatedInnerProductPolyExpStatement`, for the exponent
  `truncatedInnerProductExponent`, and through it the standard parabolic family
  `StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν` with its automorphic forms,
  constant terms and `HasPolynomialOrbit`, the four conditions on the maximal compact subgroup
  used in `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, and `IsPolyExpWithin`,
  Lapid's class `PE_{≤ l}(A)`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`):
  - Lemma 5 (2), printed p.321: for `φ, ψ ∈ 𝒜_P`,
    `I_P(φ, ψ, χ_C, ·, ω) ∈ PE^{𝔞_0^G}(⋃_{R ⊆ Q ⊆ P} (ω_Q + E_R(φ) + \overline{E_R(ψ)}))`
    outside the singular hyperplanes, where the bar conjugates each element of the multiset
    `E_R(ψ)`; this "follows from" formula (11), whose exponents are likewise
    `E_P(φ) + \overline{E_P(ψ)}`;
  - §5.1, printed pp.318–319, the analogous statement for the integrals `I_P(φ, χ_C, T, ω)` of
    one form, with the singular hyperplanes listed there, and §5.2, printed p.320, the
    singular hyperplanes `⟨ω + λ + μ̄, ϖ^∨⟩ = 0` (`λ ∈ E_P(φ)`, `μ ∈ E_P(ψ)`, `ϖ ∈ Δ̂_P`) of
    `I^G(φ, ψ, T, ω)`;
  - §4, printed pp.315–316, the classes `PE^V(A)` and `PE^V_{≤ l}(A)`;
  - Proposition 1, printed p.313, on the inner product of truncated Eisenstein series
    `E_P(·, φ(λ), λ)`, `E_{P'}(·, φ'(λ'), λ')` for imaginary parameters
    `(λ, λ') ∈ i(𝔞_P^G)^* × i(𝔞_{P'}^G)^*`;
  - Corollary 2, printed p.323: for `φ ∈ 𝒜^2_P`, `λ` outside the singular hyperplanes and
    `R ⊆ Q ⊆ G`, the unions over `λ ∈ i𝔞_P^*` of `Re E_R(𝔐_Q(φ, λ))` and of
    `Re E_R(𝔈_Q(φ, λ))` are finite subsets of the closure of `𝔞^*_{R,−}`, and the second does
    not contain `0`;
  - §7, printed p.324, equation (14), in the proof of Proposition 1. There `λ`, `λ'` are the
    imaginary parameters of Proposition 1 and `ω ∈ i𝔞_0^*` is purely imaginary and in general
    position. Corollary 2 and the second part of Lemma 5 give a finite set
    `A_7 ⊆ \overline{𝔞^*_{0,−}}` with `0 ∉ A_7` (Lapid calls it `A`; it is not the set `A` of the
    statement below) and an integer `l`, both independent of `λ`, `λ'` and `ω`, such that
    `J_2(T, ω) ∈ PE_{≤ l}(A_7 + B_{‖ω‖+‖λ‖+‖λ'‖+l}(i𝔞_0^*))`. Here `B_a(i𝔞_0^*)` is the ball of
    radius `a` around `0` in `i𝔞_0^*`, so the imaginary parts of the exponents range over a ball
    whose radius depends on these parameters.
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12
  (1999), 173–240, cited by Lapid in §5.2 for the regularized inner product.

Provenance: derived. The Lean statement fixes the cone `χ_C = τ̂_P` and the normalization of
the exponents. It takes labels for the exponents of `φ` and `ψ` as hypotheses, in the form of
finite polynomial-orbit expansions of their constant terms. Up to the shift by `ρ`, these
labels include Lapid's exponents, but they may also include unused ones, so its exponent set `A` contains the pullback of
Lapid's and can be larger. It makes the threshold for `T`, the degree
budget and the singular set explicit. For the fixed group and auxiliary data, all three are
uniform in the forms. The budget depends only on the bounds `b`, `n`, so it is also uniform in
`ω₀` and the exponents. The singular set is a function of `P` and the exponents alone, so it is
also uniform in `b` and `n`. These uniformities are features of this formulation and are not
stated in Lemma 5 (2) itself.

## The statement

`RegularizedTruncatedInnerProductPolyExpStatement` quantifies over: a number field `F`; a
connected reductive `G` (`hG`); a maximal split torus `i` (`hi`) with generic cocharacter `ν`
(`hν`); reflection data `D`; the bijectivity `hρ` of the restriction of characters of the
minimal standard parabolic to the torus; a subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` (maximal compact, Iwasawa for the
minimal standard parabolic, `hK₀`, Iwasawa for every standard parabolic, compatible with every
positive torus setup); a closed matrix embedding `rho : G → GL_N`; a smooth structure `hsmooth`
of relative dimension `d`; and a Haar measure `μ₁` on `G(𝔸)¹`. Write
`𝓕 = ofMaximalSplitTorus hG i hi ν hν`, `K_∞ = K ∩ G(F_∞)` and
`I_P(φ, ψ, T, ω) = regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP T φ ψ ω`.

The conclusion: there are a real `c₀` and a function `H` with the following properties. `H`
assigns to every finite set `SP` of characters, all `k, k' : StandardIndex F G i ν → ℕ` and all
families `λ_{S,j}`, `λ'_{S,j'} ∈ X^*(P_S) ⊗ ℂ` (`ComplexCharacterParameter F (𝓕.P S)`,
`j < k S`, `j' < k' S`) a finite set `H(SP, k, k', λ, λ')` of pairs `(X, z) ∈ V T × ℂ`, and
`X ≠ 0` for every such pair. For all `b, n : ℕ` there is `l : ℕ` with the following property.
Let `SP ⊆ simpleFinset ν hG hi` and `P = 𝓕.finsetIndex SP`; let `k S, k' S ≤ b` for every
standard index `S`, and let `λ`, `λ'` be families as above. Let `φ`, `ψ ∈ 𝒜_P`
(`𝓕.IsAutomorphicOn hsmooth K_∞ rho P`) and functions `f_{S,j}`, `f'_{S,j'}` on `G(𝔸)` satisfy,
for every `S ≤ P`,

- `𝓕.constantTerm S φ = ∑_j f_{S,j}` and `𝓕.constantTerm S ψ = ∑_{j'} f'_{S,j'}`;
- `𝓕.HasPolynomialOrbit S λ_{S,j} n f_{S,j}` and `𝓕.HasPolynomialOrbit S λ'_{S,j'} n f'_{S,j'}`;

and let `ω₀ : V T →ₗ[ℝ] ℂ` satisfy `ω₀(X) ≠ z` for every `(X, z) ∈ H(SP, k, k', λ, λ')`. Let `A`
be the set of the forms

`T ↦ ω₀(T_Q − T_G) + truncatedInnerProductExponent … S λ_{S,j} λ'_{S,j'} (T)`

over all `SQ ⊆ SP`, `S ≤ 𝓕.finsetIndex SQ`, `j`, `j'`, where
`T_Q = ArthurRelative.levelProjection hG hi ν D SQ T` and
`T_G = ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) T`. Then

- for every `T ∈ V T` with `c₀ < α(T)` for every simple relative root `α`, some `v` satisfies
  `HasRegularizedTruncatedInnerProduct … SP T φ ψ ω₀ v`; and
- there is `p : V T → ℂ` with `IsPolyExpWithin A l p` and `I_P(φ, ψ, T, ω₀) = p(T)` for all such
  `T`.

The threshold `c₀` and the function `H` depend only on the data before them. So the set
`H(SP, k, k', λ, λ')` depends only on `SP` and the exponent families (besides that data), not on
`b`, `n`, the forms, their expansions, `ω₀` or `T`. The budget `l` depends only on that data
and on `b`, `n`. Since `H` is chosen before `b` and `n`, one set of hyperplanes serves every
bound on the number of exponents and on the degrees. In particular the statement implies the
weaker one in which `H` is chosen after `b`, `n`, `l`, `SP` and the exponents, as
`H(SP, k, k', λ, λ')`.

## Correspondence with the source

- *The cone.* Lemma 5 (2) holds for every simplicial cone `C` of `𝔞_P^G`; the statement fixes
  `χ_C = τ̂_P`, the cone of `Langlands.Global.AdelicRegularizedTruncatedInnerProduct` and of
  Lemma 5 (1). On `𝔞_P^G`, `τ̂_P` is the characteristic function of the open simplicial cone
  spanned by the coroots `α^∨`, `α ∈ Δ_P`, and the `Q`-terms of `twistedTruncatedInnerProduct`
  are Lapid's `Q`-terms
  `∫_{Q(F) \ G(𝔸)¹} Λ^{T,Q}φ \overline{Λ^{T,Q}ψ} e^{⟨ω, H_Q⟩} τ_Q^P(H_Q − T) τ̂_P(H_P − T)`.
  The products of the two relative truncations agree with Lapid's. Each of the Library's
  relative truncations differs from the display on Lapid's printed p.312 by the real sign
  `(−1)^{dim 𝔞_Q^G}`, which cancels in the product; see the page of the definitions module.
- *The regularized value.* `regularizedTruncatedInnerProduct` is a chosen value of the
  meromorphic continuation. It is well defined because the continuation is unique: the
  integrals converge absolutely on a tube over a convex set of real parts, whose interior is
  connected; a meromorphic function that agrees with the integrals on a nonempty open subset of
  it agrees with them on its whole holomorphy domain there, so two such functions agree at every
  point where both are holomorphic (the clause (value) of
  `RegularizedTruncatedInnerProductBasicStatement`). So, once the first conclusion gives a value
  at `ω₀`, `I_P(φ, ψ, T, ω₀)` is the value of Lapid's continuation there.
- *The range of `T`.* Lapid takes `T` sufficiently regular in the positive Weyl chamber of
  `𝔞_0^G` (printed p.318). The statement makes this explicit as `c₀ < α(T)` for every simple
  relative root `α`. That one `c₀` serves all forms is a feature of this formulation; Lapid's
  convention does not say how the range depends on the forms.
- *Exponents.* `truncatedInnerProductExponent … S λ λ'` is
  `T ↦ ⟨λ + λ̄' − 2ρ_S, (T^G)_S⟩`. Lapid's formula (1) (printed p.311) writes `φ_R`, for
  `R = P_S`, as `∑_i e^{⟨λ_i, H_R(g)⟩} Q_i(H_R(g)) ψ_i(g)` with distinct `λ_i`, nonzero
  polynomials `Q_i` and nonzero `ψ_i` satisfying `ψ_i(ag) = δ_R(a)^{1/2} ψ_i(g)` for
  `a ∈ A_R`. A single polynomial and a single coefficient function for each exponent do not
  suffice in general. Formula (1) is read with the terms of each exponent grouped, as in
  Mœglin–Waldspurger I.3.2. The page of
  `Langlands.Global.AdelicNestedConstantTermExponentStatement` explains this reading and gives a
  `GL_1` example where one product is not enough. The
  summand of `λ_i` is `e^{⟨λ_i, H_R(g)⟩} ∑_Q Q(H_R(g)) ψ_{i,Q}(g)`, a finite sum over `Q` in a
  fixed basis of homogeneous polynomials on `𝔞_R`, with coefficient functions
  `ψ_{i,Q}(ag) = δ_R(a)^{1/2} ψ_{i,Q}(g)`. The exponents `λ_i` with nonzero grouped summand and
  these grouped summands are unique. `E_R(φ)` is the multiset of these `λ_i`, each counted one
  plus the largest degree of a basis polynomial `Q` with `ψ_{i,Q} ≠ 0` (Lapid's
  `deg Q_i + 1`). Because of the factor `δ_R^{1/2}`, Lapid's exponents are normalized. So a
  nonzero grouped summand with unnormalized label `λ`, in the sense of `HasPolynomialOrbit`,
  contributes Lapid's exponent `λ − ρ_S`. The supplied expansion `φ_R = ∑_j f_{S,j}` need not
  be Lapid's: labels may repeat and summands may vanish. Grouping the summands with equal labels
  gives, by the uniqueness above, the grouped summands of formula (1). After the zero groups are
  discarded, the remaining labels, shifted by `−ρ_S`, are the distinct elements of `E_R(φ)`.
  So every element of `E_R(φ)` is `λ_{S,j} − ρ_S` for some supplied label, and
  likewise for `ψ`. Since `ψ` enters the integrand through its complex conjugate and `ρ_S` is
  real, `(λ − ρ_S) + \overline{(λ' − ρ_S)} = λ + λ̄' − 2ρ_S`. The term
  `ω₀(T_Q − T_G) = ⟨ω₀, (T^G)_Q⟩` is Lapid's `ω_Q`. Since `T` ranges over `𝔞_0` and `I_P`
  depends on `T` only through `T^G`, all exponents are composed with `T ↦ T^G`. Hence the
  pullback along `T ↦ T^G` of the support `⋃_{R ⊆ Q ⊆ P} (ω_Q + E_R(φ) + \overline{E_R(ψ)})`
  of Lemma 5 (2) is contained in `A`. `A` is an allowed set of exponents and can be larger: it
  also contains the forms built from labels of zero groups. For example, for `φ = ψ = 0`,
  expanded with one zero summand of an arbitrary label along every `P_S`, `E_R(0)` is empty
  but `A` is not. Multiplicities are not recorded in `A`; the budget `l` bounds them.
- *Singular hyperplanes.* Lapid's "outside the singular hyperplanes" becomes the finite set
  `H(SP, k, k', λ, λ')` of affine hyperplanes `{ω : ω(X) = z}` of `𝔞_{0,ℂ}^*`, given by a
  function of `SP` and the exponent families. In Lapid's §5.2 display (printed p.320) they are
  `⟨ω + λ + μ̄, ϖ^∨⟩ = 0` with `λ ∈ E_P(φ)`, `μ ∈ E_P(ψ)`, again with the exponent of `ψ`
  conjugated. In the outline below (step 3) the hyperplanes of the `Q`-term are
  `⟨ω + λ_{Q,j} + λ̄'_{Q,j'} − 2ρ_Q, X_i⟩ = 0`, for the labels `λ_{Q,j}`, `λ'_{Q,j'}` along `Q`
  and the edges `X_i` of the simplicial cone of that term; these edges depend only on `Q` and
  `P`. So the hyperplanes are determined by `SP` and the labels. The degree bound `n` changes
  only the orders of the poles, and `b` only bounds how many labels there are. Choosing `H` as a
  function of this data, before `b`, `n` and the forms, so that it serves every pair of forms
  with these exponents, is a feature of this formulation.
- *Existence of the continuation.* The statement includes that the continuation is holomorphic
  at `ω₀`, so that `regularizedTruncatedInnerProduct` is the continued value there.
- *Uniformity.* The threshold, the budget `l` and the hyperplane sets do not depend on the
  forms. `l` depends neither on `ω₀` nor on the exponents, and the hyperplane sets do not depend
  on `b` or `n`. The exponent set `A` is not uniform: it is given explicitly in terms of `ω₀`
  and the exponents. The statement allows every complex `ω₀` off the hyperplanes, as Lemma 5 (2)
  does. Lapid's application in §7 has a different shape and a narrower regime. There `λ`, `λ'`
  are the imaginary parameters of the Eisenstein series of Proposition 1 (printed p.313), and
  `ω ∈ i𝔞_0^*` is purely imaginary and in general position (printed p.324). In this regime
  Corollary 2 (printed p.323) bounds the real parts of the exponents of the constant terms by
  finite sets, uniformly in the imaginary parameter. With the second part of Lemma 5 it gives
  equation (14): a finite set `A_7` of real exponents with `0 ∉ A_7` and the budget `l`, both
  independent of `λ`, `λ'` and `ω`. The imaginary parts of the exponents range over the ball
  `B_{‖ω‖+‖λ‖+‖λ'‖+l}(i𝔞_0^*)`, whose radius depends on them. The real-part description needs
  this regime. For a complex `ω₀` the term `ω₀(T_Q − T_G)` of `A` shifts the real parts by
  `Re ω₀` on `𝔞_Q^G`, and for non-imaginary Eisenstein parameters Corollary 2 does not apply.
  The statement here does not itself assert a decomposition of `A` of the (14) shape.

## Why it is true

The following outline explains the statement; it is not proved here.

1. *Iwasawa decomposition.* For `Q ⊆ P` the `Q`-term of `I_P` is
   `∫_{𝔞_Q^G} e^{⟨ω − 2ρ_Q, X⟩} τ_Q^P(X − T) τ̂_P(X − T) F_Q(X) dX` with the fibre integral
   `F_Q(X) = ∫_K ∫_{M_Q(F) \ M_Q(𝔸)¹} Λ^{T,Q}φ(e^X m k) \overline{Λ^{T,Q}ψ(e^X m k)} dm dk`.
2. *The fibre integral.* The relative truncation `Λ^{T,Q}φ` only involves the constant terms
   `φ_R`, `R ⊆ Q`, so `Λ^{T,Q}φ = Λ^{T,Q}φ_Q`. The constant term `φ_Q = ∑_j f_{Q,j}` is a finite
   sum of functions with generalized exponents `λ_{Q,j}` for `𝔄_Q`, which is central in `M_Q`.
   Grouping equal labels gives its generalized eigencomponents, and likewise for `ψ_Q`. For the
   components with labels `λ_{Q,j}`, `λ'_{Q,j'}`, `X ↦ F_Q(X)` is
   `e^{⟨λ_{Q,j} + λ̄'_{Q,j'}, X⟩}` times a polynomial in `X`, whose coefficients are Levi inner
   products of relatively truncated forms in `𝒜_Q`. These are polynomial exponential in `T`
   with exponents `⟨λ + λ̄' − 2ρ_R, (T^Q)_R⟩` for labels `λ`, `λ'` along the `P_S = R ⊆ Q`
   (formula (11) for `M_Q`, `RelativeTruncatedInnerProductPolyExpStatement`). The constant term
   along `R` of a component is the sum of the terms `f_{R,i}` whose labels restrict on `𝔞_Q` to
   the label of the component.
3. *The cone integral.* The set `{X : τ_Q^P(X − T) τ̂_P(X − T) = 1}` is `(T^G)_Q` plus a
   simplicial cone in `𝔞_Q^G`. The integral of `e^{⟨Λ, X⟩}` times a polynomial over it converges
   for `Re Λ` negative on the cone, and is `e^{⟨Λ, (T^G)_Q⟩}` times a polynomial in `T` and a
   rational function of `Λ` whose denominator is a product of powers of the forms `⟨Λ, X_i⟩`
   for the edges `X_i` of the cone. Here `Λ = ω + λ_{Q,j} + λ̄'_{Q,j'} − 2ρ_Q` on `𝔞_Q^G`, where
   `λ_{Q,j}`, `λ'_{Q,j'}` are the labels of the two components along `Q`. So the singular set is
   the finite union of the hyperplanes `⟨ω + λ_{Q,j} + λ̄'_{Q,j'} − 2ρ_Q, X_i⟩ = 0`. Their
   positions depend only on `Q`, `P` and the labels. The degrees of the polynomials, bounded in
   terms of `n`, change only the orders of the poles. If the component comes from terms along
   `R ⊆ Q` with labels `λ`, `λ'`, then `λ` restricts to `λ_{Q,j}` on `𝔞_Q`, `λ'` to `λ'_{Q,j'}`,
   and `ρ_R` to `ρ_Q`. So the combined exponent is
   `⟨ω, (T^G)_Q⟩ + ⟨λ + λ̄' − 2ρ_R, (T^Q)_R + (T^G)_Q⟩ = ω₀(T_Q − T_G) + ⟨λ + λ̄' − 2ρ_R, (T^G)_R⟩`.
4. *Budget.* The numbers of components and the degrees are bounded in terms of `b`, `n` and `G`,
   and away from the singular hyperplanes the cone integrals do not raise the degrees beyond a
   bound depending on the same data.

## Use

Together with the first part of Lapid's Lemma 5, this makes the remainder of the inner product
of truncated Eisenstein series a polynomial exponential function of `T` for `ω` in general
position; Lapid's Lemma 1 then passes to the limit `ω → 0` (Lapid, §7).

## Scope

The statement concerns the cone `χ_C = τ̂_P`, the canonical family `ofMaximalSplitTorus` and `T`
in a translated chamber. It gives no formula for `p`. Of the hyperplane sets it asserts only
that they are finite, that their directions `X` are nonzero, and that they depend only on `SP`
and the exponent families. Nothing is proved here.
