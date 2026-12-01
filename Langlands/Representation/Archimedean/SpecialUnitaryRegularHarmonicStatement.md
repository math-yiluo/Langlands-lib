# Harmonic forms on `𝔭` with regular coefficients for `SU(p, q)`

This module states that, for an irreducible finite-dimensional representation `F` of
`𝔰𝔩_n(ℂ)` of regular highest weight, the alternating forms on `𝔭 = 𝔤/𝔨` with values in `F`
that are killed by the two Koszul differentials of `𝔭⁺` and `𝔭⁻` and by their adjoints vanish
outside degree `p q` (`SpecialUnitaryRegularHarmonicStatement`). It does not prove the
statement. All declarations are in namespace `Langlands.Archimedean`.

The statement is derived here from Kostant's theorem on `𝔲`-cohomology and finite-dimensional
Hodge theory; the derivation is given below. It contains no unitary representation of
`SU(p, q)`: it is a statement about `F` alone, the source of the degree `p q` in the theorem
of Vogan and Zuckerman for regular coefficients (`SpecialUnitaryRegularVanishingStatement` of
the module `Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement`).

## Sources

- A. W. Knapp and D. A. Vogan, Jr., *Cohomological Induction and Unitary Representations*,
  Princeton Mathematical Series 45, Princeton University Press, 1995, Chapter IV, §9
  (printed pages; PDF page = printed page + 22): (4.133) and Lemma 4.134 (p. 305), the cocycle
  (4.136) (p. 307), the set (4.137) and the action (4.138b) (p. 307), Theorem 4.139
  (Kostant's Theorem, general case, pp. 307–308), Lemma 4.140 (p. 308) and the proof of the
  first part of Theorem 4.139 (pp. 309–310).
- B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Graduate Texts in
  Mathematics 222, Springer, 2015: Theorem 5.6 (p. 119) and Proposition 13.11 (p. 378), to
  integrate `F` to `SU(n)`; the proof of Theorem 4.28 (pp. 93–94) and Proposition 4.8 (p. 80),
  for an inner product on `F` for which `𝔰𝔲(n)` acts skew-adjointly (Weyl's unitary trick).

## Conventions and definitions

`𝔤 = 𝔰𝔩_n(ℂ)` is `LieAlgebra.SpecialLinear.sl (Fin n) ℂ`, `p ≤ n`, `q = n - p`, and
`𝔨 = specialUnitaryCompactLie n p`, the trace-zero matrices commuting with the signature
matrix, that is the block-diagonal ones for the blocks `{a < p}` and `{b ≥ p}` of indices.
Indices are `0, …, n - 1`, so "`a < p ≤ b`" means that `a` lies in the first block and `b` in
the second. `𝔭⁺` is the space of matrices supported in the upper right block (entries
`(a, b)` with `a < p ≤ b`) and `𝔭⁻` the space of those supported in the lower left block;
`𝔤 = 𝔨 ⊕ 𝔭⁺ ⊕ 𝔭⁻`, and `𝔭⁺`, `𝔭⁻` are abelian Lie subalgebras normalized by `𝔨`.

- `upperBlockMatrix n p X`: the trace-zero matrix with entries `X_{ab}` for `a < p ≤ b` and
  `0` elsewhere; `lowerBlockMatrix n p X`: entries `X_{ba}` for `a < p ≤ b`, `0` elsewhere.
- `specialUnitaryUpperBlock n p` and `specialUnitaryLowerBlock n p`: the linear maps
  `x ↦ x⁺` and `x ↦ x⁻` of `𝔤` to itself, the projections onto `𝔭⁺` and `𝔭⁻` along the
  other two summands.
- `slMatrixUnit n a b = slProjection ℂ (Fin n) (E_{ab})`, with `slProjection` from the module
  `Langlands.Representation.Archimedean.SpecialLinearCasimir` (`X ↦ X - (tr X / n) · 1`). For
  `a ≠ b` it is the matrix unit `E_{ab}` itself; the statement only uses it for `a < p ≤ b`.

`HasRegularHighestWeight n σ` and `IsIrreducibleLieRepresentation σ` are those of
`SpecialUnitaryRegularCohomologyStatement`: `σ` has a nonzero vector killed by the strictly
upper triangular matrices, on which the diagonal matrices act through a strictly decreasing
`μ : Fin n → ℤ`, so that the highest weight for the upper triangular Borel subalgebra is
regular.

## Statement

`SpecialUnitaryRegularHarmonicStatement`: let `p ≤ n`, let `σ : 𝔤 → End_ℂ(F)` be an
irreducible representation on a finite-dimensional complex vector space with
`HasRegularHighestWeight n σ`, let `i ≠ p (n - p)`, and let `f` be an alternating `i`-linear
map `𝔤^i → F` such that

1. `f(x) = 0` whenever some argument `x_j` lies in `𝔨`;
2. `∑_j (-1)^j σ(x_j⁺) f(x₀, …, x̂_j, …, x_i) = 0` for all `x ∈ 𝔤^{i+1}` (written with
   `Fin.removeNth j x`);
3. `∑_j (-1)^j σ(x_j⁻) f(x₀, …, x̂_j, …, x_i) = 0` for all `x ∈ 𝔤^{i+1}`;
4. `∑_{a < p ≤ b} σ(E_{ba}) f(x[m ↦ E_{ab}]) = 0` for all `x ∈ 𝔤^i` and every slot `m`
   (written with `Function.update x m`);
5. `∑_{a < p ≤ b} σ(E_{ab}) f(x[m ↦ E_{ba}]) = 0` for all `x ∈ 𝔤^i` and every slot `m`.

Then `f = 0`.

By condition 1, `f` is an element of `Λ^i(𝔤/𝔨)^* ⊗ F = Λ^i(𝔭)^* ⊗ F`. Conditions 2 and 3
say `∂ f = 0` and `∂̄ f = 0` for the Koszul differentials of the abelian Lie algebras `𝔭⁺` and
`𝔭⁻` acting on `F`; conditions 4 and 5 say that the contractions
`∂^♮ f = ∑_{a < p ≤ b} σ(E_{ba}) f(E_{ab}, ·)` and `∂̄^♮ f = ∑_{a < p ≤ b} σ(E_{ab}) f(E_{ba}, ·)`
vanish (since `f` is alternating, the slot of the contraction only changes a sign). In the
Lean statement the sums over `a < p ≤ b` are written as sums over all `a, b : Fin n` of
`if (a : ℕ) < p ∧ p ≤ (b : ℕ) then … else 0`.

## How it follows from the sources

If `p = 0` or `p = n`, or `n ≤ 1`, then `𝔨 = 𝔤`, `p q = 0`, so `i ≥ 1` and condition 1 gives
`f = 0`. Assume `0 < p < n`.

**Setting.** Let `G = SU(n)`, `T` the diagonal maximal torus, `Δ⁺ = {e_a - e_b | a < b}` with
Borel subalgebra the upper triangular matrices, `Δ(𝔭⁺) = {e_a - e_b | a < p ≤ b}`, and
`Δ⁺(𝔨) = Δ⁺ ∖ Δ(𝔭⁺)`. Then `𝔮 = 𝔨 ⊕ 𝔭⁺` (block upper triangular matrices) is a parabolic
subalgebra containing the Borel subalgebra, with Levi factor `𝔨`, Levi subgroup
`L = S(U(p) × U(q))` and nilradical `𝔲 = 𝔭⁺`. Likewise `Δ'⁺ = Δ⁺(𝔨) ∪ Δ(𝔭⁻)` is a positive
system, and `𝔮⁻ = 𝔨 ⊕ 𝔭⁻` is a parabolic subalgebra with the same Levi factor containing the
corresponding Borel subalgebra, with nilradical `𝔭⁻`.

Since `SU(n)` is simply connected, `σ` restricted to `𝔰𝔲(n)` integrates to an irreducible
representation of `SU(n)` on `F` (Hall, Theorem 5.6 and Proposition 13.11) with highest weight
`λ` given by `μ`; `λ` is regular. Averaging over the compact group `SU(n)` (Hall, proof of
Theorem 4.28) gives an `SU(n)`-invariant inner product `h` on `F`, for which `𝔰𝔲(n)` acts
skew-adjointly (Hall, Proposition 4.8); writing
`E_{ab} = X + iY` with `X, Y ∈ 𝔰𝔲(n)` gives `σ(E_{ab})^* = σ(E_{ba})`.

**Hodge theory for `𝔭⁺`.** Let `C^r = Hom_ℂ(Λ^r 𝔭⁺, F)`, the complex (4.138a) computing
`H^r(𝔭⁺, F)`; since `𝔭⁺` is abelian its differential is
`(d ω)(y₀, …, y_r) = ∑_j (-1)^j σ(y_j) ω(y₀, …, ŷ_j, …, y_r)`, and `L` acts by (4.138b),
`(l ω)(ξ) = l(ω(Ad(l)^{-1} ξ))`, commuting with `d`. Give `C^r` the inner product
`⟨ω, ω'⟩ = ∑_s h(ω(E_s), ω'(E_s))`, summed over all `r`-tuples `s` of matrix units `E_{ab}`,
`a < p ≤ b`; it is `L`-invariant, because these matrix units are an orthonormal basis of `𝔭⁺`
for the `Ad(L)`-invariant form `tr(X Yᴴ)` and `h` is `L`-invariant. Reindexing the sum
(using that `ω'` is alternating) and `σ(E_{ab})^* = σ(E_{ba})` give
`⟨d ω, ω'⟩ = (r + 1) ⟨ω, d^♮ ω'⟩` with `(d^♮ ω')(y₁, …, y_r) = ∑_{a < p ≤ b} σ(E_{ba}) ω'(E_{ab}, y₁, …, y_r)`,
so `d^♮` is a positive multiple of the adjoint of `d` in each degree. Hence the harmonic space
`ℋ^r = ker d ∩ ker d^♮ ⊆ C^r` is the orthogonal complement of `im d` in `ker d`, it is
`L`-stable, and `ℋ^r → H^r(𝔭⁺, F)` is an isomorphism of `L`-modules.

**Kostant's theorem.** By Theorem 4.139 for `G`, `T`, `𝔮` and `L`, `H^r(𝔭⁺, F)` is the
direct sum, with multiplicity one, of the irreducible `L`-modules of highest weight
`w(λ + δ) - δ` for `w ∈ W` with `Δ⁺(w) ⊆ Δ(𝔭⁺)` ((4.137)) and `ℓ(w) = r`, where
`Δ⁺(w) = {α ∈ Δ⁺ | w^{-1} α < 0}` and `ℓ(w) = |Δ⁺(w)|` ((4.133)). The proof of the first part
of the theorem (via Lemma 4.140) shows that the weight `w(λ + δ) - δ` occurs in `C^{ℓ(w)}` with
multiplicity one, coming only from the weight `wλ` of `F` and the set `Δ⁺(w)` of roots of
`𝔭⁺`. Its weight space is therefore spanned by the cocycle `ω_w` of (4.136), whose values lie
in the line `ℂ v_{wλ}` of the extremal weight `wλ`. So each irreducible summand of `ℋ^r` is
generated, as a `U(𝔨)`-module, by a multiple of `ω_w`.

**Values.** For a subspace `C ⊆ C^r` let `Val(C) ⊆ F` be the span of all values `ω(y)`,
`ω ∈ C`. For `Y ∈ 𝔨`, `(Y ω)(y) = σ(Y) ω(y) - ∑_j ω(y₁, …, [Y, y_j], …, y_r)`, so
`Val(U(𝔨) ω) ⊆ U(𝔨) Val(ω)`, and

`Val(ℋ^r) ⊆ ∑_{w : Δ⁺(w) ⊆ Δ(𝔭⁺), ℓ(w) = r} U(𝔨) v_{wλ}`.

For such `w`, `ν = wλ` is regular and `Δ⁺(𝔨)`-dominant, `v_ν` is killed by the root vectors of
`Δ⁺(𝔨)` (`ν + α = w(λ + w^{-1} α)` with `w^{-1} α > 0` is not a weight of `F`), and `U(𝔨) v_ν`
is the irreducible `𝔨`-submodule of `F` of highest weight `ν` (`F` is completely reducible
under `L`). Distinct extremal weights give non-isomorphic summands, so the sum of the
`U(𝔨) v_ν` over all `Δ⁺(𝔨)`-dominant extremal weights `ν` of `F` is direct. Since `λ` is
regular dominant, a root `α ∈ Δ⁺` lies in `Δ⁺(w)` if and only if `⟨wλ, α⟩ < 0`; as `ν = wλ` is `Δ⁺(𝔨)`-dominant,
`ℓ(w) = #{α ∈ Δ(𝔭⁺) | ⟨ν, α⟩ < 0}`. Thus `Val(ℋ^r)` lies in the sum of the `U(𝔨) v_ν` over the
set `M⁺_r` of regular `Δ⁺(𝔨)`-dominant extremal weights `ν` with
`#{α ∈ Δ(𝔭⁺) | ⟨ν, α⟩ < 0} = r`.

**The same for `𝔭⁻`.** The same argument for the positive system `Δ'⁺`, the parabolic
subalgebra `𝔮⁻`, the differential `d̄` of `𝔭⁻` and its adjoint multiple
`(d̄^♮ ω)(z₁, …) = ∑_{a < p ≤ b} σ(E_{ab}) ω(E_{ba}, z₁, …)` (using `σ(E_{ba})^* = σ(E_{ab})`)
shows that the values of the harmonic `t`-forms `ℋ̄^t` on `𝔭⁻` lie in the sum of the
`U(𝔨) v_ν` over the set `M⁻_t` of regular `Δ⁺(𝔨)`-dominant extremal weights `ν` with
`#{α ∈ Δ'⁺ | ⟨ν, α⟩ < 0} = #{α ∈ Δ(𝔭⁻) | ⟨ν, α⟩ < 0} = #{α ∈ Δ(𝔭⁺) | ⟨ν, α⟩ > 0} = t`.
Since `⟨ν, α⟩ ≠ 0` for regular `ν`, `M⁺_r ∩ M⁻_t` is empty unless `r + t = |Δ(𝔭⁺)| = p q`.

**Conclusion.** Let `f` satisfy conditions 1–5 with `i ≠ p q`. Take `y ∈ (𝔭⁺)^r` and
`z ∈ (𝔭⁻)^t` with `r + t = i`. The form `ω = f(·, z)` on `𝔭⁺` lies in `ℋ^r`: `d ω = 0` is
condition 2 at `(y₀, …, y_r, z)`, because `z_k⁺ = 0` and `y_j⁺ = y_j`, and `d^♮ ω = 0` is
condition 4 with `m` the first slot. So `f(y, z) ∈ Val(ℋ^r)`. In the same way, after moving
`z` to the front (which changes `f(y, z)` by a sign), conditions 3 and 5 give
`f(y, z) ∈ Val(ℋ̄^t)`. Since `r + t ≠ p q`, the sets `M⁺_r` and `M⁻_t` are disjoint, and since
the sum of the `U(𝔨) v_ν` is direct, `f(y, z) = 0`. As `𝔤 = 𝔨 ⊕ 𝔭⁺ ⊕ 𝔭⁻` and `f` is
multilinear, alternating and vanishes on arguments in `𝔨`, `f = 0`.

For the trivial representation `F = ℂ`, whose highest weight `0` is not regular, all four
operators vanish and every alternating form on `𝔭` lies in the joint kernel, in every degree
from `0` to `2 p q`; so the regularity hypothesis cannot be dropped.
