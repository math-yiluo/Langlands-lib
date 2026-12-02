# Truncated Eisenstein families: the remainder in general position, by the first limit

Module `Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderGeneralPositionReduction` states
and proves the reduction `LocalTruncatedEisensteinFamilyRemainderGeneralPositionReductionStatement`:

`PolynomialExponentialLimitStatement → RegularizedTruncatedInnerProductBasicStatement →
RegularizedTruncatedInnerProductAlternatingSumStatement →
RegularizedTruncatedInnerProductPolyExpStatement →
LocalTruncatedEisensteinFamilyMainTermSplittingStatement →
LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement`.

The theorem `localTruncatedEisensteinFamilyRemainderGeneralPositionReduction` proves it, with the
standard axioms only. The five hypotheses are

- Lapid's Lemma 1,
  [`Langlands.Analysis.PolynomialExponentialLimitStatement`](../Analysis/PolynomialExponentialLimitStatement.md);
- the basic properties of the regularized integrals `I_Q`,
  [`RegularizedTruncatedInnerProductBasicStatement`](AdelicRegularizedTruncatedInnerProductBasicStatement.md):
  uniqueness of values, openness of the set where a value exists, holomorphy there, and
  sesquilinearity for `T` beyond a threshold;
- Lapid's Lemma 5 (1),
  [`RegularizedTruncatedInnerProductAlternatingSumStatement`](AdelicRegularizedTruncatedInnerProductAlternatingSumStatement.md):
  the inner product of truncated forms is the alternating sum of the `I_Q` of their constant terms;
- Lapid's Lemma 5 (2),
  [`RegularizedTruncatedInnerProductPolyExpStatement`](AdelicRegularizedTruncatedInnerProductPolyExpStatement.md):
  each `I_Q` is polynomial exponential in `T` for `ω` off finitely many hyperplanes;
- the splitting of the constant terms of the two Eisenstein families into main parts and
  remainders, with the exponents of the cross pairs and the value of the main part at `ω = 0`,
  [`LocalTruncatedEisensteinFamilyMainTermSplittingStatement`](AdelicTruncatedEisensteinFamilyMainTermSplittingStatement.md).

The conclusion is
[`LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement`](AdelicTruncatedEisensteinFamilyRemainderGeneralPositionStatement.md).
The proof is Lapid's first limit (2011, §7, pp.323–324): `J = J_1(T, ω) + J_2(T, ω)`, the limit
`ω → 0` of `J_1(T, ω)` is the main term, and Lemma 1 passes the polynomial exponential form of
`J_2(T, ω)` to the limit.

## Auxiliary lemmas

In the namespace `Langlands.Analysis`:

- `exists_linearForm_ne_zero_of_finset`: for a finite set `N` of nonzero vectors of a real vector
  space `V`, some real linear form on `V` vanishes at no element of `N`. Proof: the kernels of the
  evaluations at the elements of `N` are proper subspaces of the dual
  (`Module.Projective.exists_dual_ne_zero`), and a vector space over an infinite field is not a
  finite union of proper subspaces (`Subspace.biUnion_ne_univ_of_top_notMem`).
- `abs_linearForm_le`: for a basis `b` of `V` (indexed by a finite type) and a real linear form
  `f`, `|f w| ≤ (∑_k |b^*_k(w)|) · ∑_k |f(b_k)|`, by expanding `w` in the basis.
- `tendsto_comp_add_smul_of_isHolomorphicInCoordinatesOn`: let `f` be holomorphic in linear
  coordinates on a set `E` of a finite-dimensional complex vector space (`IsHolomorphicInCoordinatesOn`)
  with `E` open in every linear coordinate system, let `x₀ ∈ E`, `y` a vector and `t_n → 0` in `ℂ`.
  Then `f(x₀ + t_n y) → f(x₀)`. Proof: in the coordinates of `Module.finBasis`, `f` is complex
  differentiable on the open preimage of `E` (`mdifferentiableOn_iff_differentiableOn`), hence
  continuous at the preimage of `x₀`.

Private lemmas of the module show that `IsPolyExpWithin A l` (Lapid's class `PE_{≤ l}(A)`)
contains `0` for `l = 0`, is closed under multiplication by constants, and that a sum of an
element of `PE_{≤ l}(A)` and one of `PE_{≤ l'}(A)` lies in `PE_{≤ l + l'}(A)`, and likewise for
finite sums.

The lemma `exists_polyExp_of_tendsto_on_cone` (Lemma 1 on translated chambers of `V T`, for
exponents with real parts in a finite set and imaginary parts bounded by a function) is in
[`Langlands.Analysis.PolynomialExponentialCoordinateLimit`](../Analysis/PolynomialExponentialCoordinateLimit.md).
The Library's `constantTermAutomorphy` gives that the constant term along `Q` of an automorphic
form on `G` lies in `𝒜_Q`.

## The proof

The subgroup `K` is the one of the splitting proposition; the three statements on the
regularized integrals hold for every `K` with the four conditions and are applied to it. Fix the
data of the target, with the compact set `C`, and write `λ = i e(x.1)`, `λ' = i e(x.2)`,
`J(T)` for the integral of `Λ^T E(λ) · conj(Λ^T E'(λ'))` and `M(T)` for `mainTerm T λ λ'`. The
real vector space `V T` is finite-dimensional (`IsSplitTorus.finite_realCocharacterSpace`); let
`b₀` be the basis `Module.finBasis ℝ (V T)`.

1. **Constants.** The splitting proposition gives `A₀`, `bnd`, `nd`, its threshold `c_S`,
   `bound₀` and `Z`. Lemma 5 (1) gives a threshold `c_A`; Lemma 5 (2) gives a threshold `c_P`,
   a function `H_P` that assigns to `SP` and two exponent families a finite set of hyperplanes,
   and, for `b = bnd` and `n = nd`, a budget `l₀`; the basic properties give the threshold `c_B`
   of their sesquilinearity clause. For `SQ ⊆ Δ_0` let
   `L_SQ = levelProjection SQ − levelProjection Δ_0`, the map `T ↦ T_Q − T_G`. The data of the
   conclusion are `A = A₀`, the same `Z`, `c₀ = max(c_A, c_P, c_S, c_B)`,
   `l = ∑_{SQ ⊆ Δ_0} 3 l₀` and

   `bound X = bound₀ X + ∑_{SQ ⊆ Δ_0} ∑_k |b₀^*_k(L_SQ X)|`.

   They are chosen before `x`. Let `B` be the set of complex forms with real part in `A₀` and
   imaginary part bounded by `bound`.
2. **Lemma 5 (2) for one pair of families.** Let `(φ_Q, ψ_Q)` be one of the four pairs of parts
   `(M_Q, M'_Q)`, `(M_Q, ℰ'_Q)`, `(ℰ_Q, M'_Q)`, `(ℰ_Q, ℰ'_Q)`, for all `SQ ⊆ Δ_0` at once, with
   their expansions. Applying Lemma 5 (2) with `SP = SQ` for each `SQ` and taking the union over
   `SQ` of the sets `H_P(SQ, k, k', λ, λ')` for the exponent families of the pair gives one finite
   set `H` of pairs `(X, z)` with `X ≠ 0` such that for
   every `ω₀` with `ω₀(X) ≠ z` on `H` and every `SQ`: `I_Q(φ_Q, ψ_Q, T, ω₀)` is a value of the
   continuation for `T` beyond `c_P` (by the uniqueness of values in the basic properties), and,
   if the exponents of the pair satisfy the cross-pair condition of the splitting proposition and
   `Re ω₀ = 0`, `|Im ω₀(X)| ≤ ∑_k |b₀^*_k(X)|`, then `T ↦ I_Q(φ_Q, ψ_Q, T, ω₀)` agrees beyond `c_P`
   with an element of `PE_{≤ l₀}(B)`. For the latter, every exponent
   `ω₀ ∘ L_SQ' + truncatedInnerProductExponent … S ν ν'` of Lemma 5 (2) (`SQ' ⊆ SQ`, `P_S ⊆ Q'`)
   has the real part of `truncatedInnerProductExponent … S ν ν'`, which lies in `A₀`, and an
   imaginary part bounded by `∑_k |b₀^*_k(L_SQ' X)| + bound₀ X ≤ bound X`.
3. **A sequence `ω_n → 0`.** Let `H₁, …, H₄` be the sets of step 2 for the four pairs. By
   `exists_linearForm_ne_zero_of_finset` there is a real linear form `ω_r` with `ω_r(X) ≠ 0` for
   every `(X, z)` in their union. Put `ε = 1 / (1 + ∑_k |ω_r(b₀ k)|)`,
   `t_n = i ε / (n + 1)` and `ω_c = ω_r` viewed as a complex-valued form. For each `(X, z)` the
   numbers `t_n ω_r(X)` are nonzero and tend to `0`, so they differ from `z` for all large `n`;
   choose `N₀` that works for the finite union and let `ω_n = t_{n+N₀} ω_c`. Then `ω_n → 0`, every
   `ω_n` avoids all hyperplanes, `Re ω_n = 0`, and, by `abs_linearForm_le`,
   `|Im ω_n(X)| ≤ ε ∑_k |b₀^*_k(X)| · ∑_k |ω_r(b₀ k)| ≤ ∑_k |b₀^*_k(X)|`.
4. **`J = J_1(T, ω_n) + J_2(T, ω_n)`.** Fix `x ∈ C ∖ Z` with nonzero denominators, `n`, and `T`
   beyond `c₀`. Write `J_1(T, ω) = ∑_Q (−1)^{|Δ_0| − |SQ|} I_Q(M_Q, M'_Q, T, ω)` and let
   `J_2(T, ω)` be the same alternating sum of the sums of the three cross terms. By step 2 the four
   pairs have values at `ω_n`. Sesquilinearity (`T` is beyond `c_B`; with the families `![M_Q, ℰ_Q]`,
   `![M'_Q, ℰ'_Q]` and coefficients `1`) gives the value of the sum of the four at
   `(M_Q + ℰ_Q, M'_Q + ℰ'_Q) = (E(λ)_Q, E'(λ')_Q)`. The constant terms lie in `𝒜_Q`
   (`constantTermAutomorphy`, since `E(λ)`, `E'(λ')` lie in `𝒜_G`), so by uniqueness this sum is
   `I_Q(E(λ)_Q, E'(λ')_Q, T, ω_n)`. Lemma 5 (1) at `ω_n` then gives
   `J(T) = J_1(T, ω_n) + J_2(T, ω_n)`.
5. **`J_1(T, ω_n) → M(T)`.** By the splitting proposition, `I_Q(M_Q, M'_Q, T, ·)` has a value
   `v_Q` at `ω = 0`. By the basic properties, the set of `ω` where a value exists is open in
   linear coordinates and the regularized value is holomorphic on it, and `v_Q` is the regularized
   value at `0`. By `tendsto_comp_add_smul_of_isHolomorphicInCoordinatesOn` (with `x₀ = 0`,
   `y = ω_c`, `t = t_{n+N₀}`), `I_Q(M_Q, M'_Q, T, ω_n) → v_Q`. Hence
   `J_1(T, ω_n) → ∑_Q (−1)^{|Δ_0| − |SQ|} v_Q = M(T)`, and `J_2(T, ω_n) → J(T) − M(T)`.
6. **`J_2(T, ω_n)` is polynomial exponential.** The cross pairs satisfy the cross-pair condition
   of the splitting proposition and `ω_n` the bounds of step 3, so by step 2 each cross term agrees
   beyond `c_P` with an element of `PE_{≤ l₀}(B)`; the three cross terms of one `Q` give an element
   of `PE_{≤ 3l₀}(B)`, and the alternating sum over `Q` an element of `PE_{≤ l}(B)`. So for every
   `n`, `T ↦ J_2(T, ω_n)` agrees beyond `c₀` with `∑_j P_j(T) e^{λ_j(T)}` with exponents in `B`
   and `∑_j (deg_j + 1) ≤ l`; the representation depends on `n`.
7. **The limit.** `exists_polyExp_of_tendsto_on_cone`, applied with Lemma 1, the finite set `A₀`,
   the function `bound`, the count `l`, the chamber given by the forms `eval T α` (`α ∈ Δ_0`) and
   the constant `c₀`, to `f_n = J_2(·, ω_n)` and `g = J − M`, gives the representation of
   `J(T) − M(T)` required by the target, with real parts in `A₀`, imaginary parts bounded by
   `bound` and count at most `l`.

## Sources

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein` (volume PDF; PDF page = printed page
+ 9):

- §4, pp.315–316: the classes `PE_{≤ l}(A)` and Lemma 1.
- §5, Lemma 5, p.321.
- §7, pp.323–324: using Lemma 5 (1) and the decomposition (12), `J(T) = J_1(T, ω) + J_2(T, ω)`
  for `ω` in general position; by Corollary 2 and Lemma 5 (2), (14):
  `J_2(T, ω) ∈ PE_{≤ l}(A + B_{‖ω‖+‖λ‖+‖λ'‖+l}(i𝔞_0^*))` with `0 ∉ A` finite and `A`, `l`
  independent of `λ`, `λ'`, `ω`, for `ω ∈ i𝔞_0^*` in general position. For `(λ, λ')` in general
  position, `J_1(T, ω)` is holomorphic at `ω = 0` with `J_1(T, 0) = M(T)`; for a sequence `ω_n`
  of `i𝔞_0^*` converging to `0` outside the singular hyperplanes of `J_1(T, ω)` and `J_2(T, ω)`,
  `R(T) = lim J_2(T, ω_n)`, and Lemma 1 with (14) gives
  `R(T) ∈ PE_{≤ l}(A + B_{‖λ‖+‖λ'‖+l}(i𝔞_0^*))`.

The proof follows this argument. Lapid's ball `B_{‖ω‖+‖λ‖+‖λ'‖+l}(i𝔞_0^*)` becomes the pointwise
bound `bound`: the part `bound₀` bounds the imaginary parts of the cross-pair exponents (the
splitting proposition), and the part `∑_{SQ} ∑_k |b₀^*_k(L_SQ X)|` bounds `|Im ω_n(T_Q − T_G)|`
along the whole sequence, which is chosen in a fixed bounded set. The sequence is taken on one
complex line `t ω_c`, which suffices because the regularized values are holomorphic, hence
continuous, at `ω = 0`.
