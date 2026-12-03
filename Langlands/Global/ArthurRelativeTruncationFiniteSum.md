# Finite linear combinations and relative Arthur truncation

Module `Langlands.Global.ArthurRelativeTruncationFiniteSum` shows that the
relative truncation operator `Λ^{T,P}` (`relativeTruncation`) is linear on
finite linear combinations of suitable functions. It is the relative analogue
of `truncation_finsetSum` in `Langlands.Global.ArthurTruncationFiniteSum`.

The setting is that of `relativeTruncation`: a connected reductive group `G`
over a number field `F`, a maximal split torus `i`, a generic cocharacter `ν`,
relative root reflection data `D`, an Iwasawa compact subgroup `K` for the
minimal parabolic, and the comparison `hρ`. The standard parabolic subgroup
`P` has `Δ_0^P = SP ⊆ Δ_0`, and `T ∈ 𝔞_0` is the truncation parameter.
Recall

`Λ^{T,P} φ(x) = ∑_{P_0 ⊆ Q ⊆ P} (−1)^{|SP ∖ SQ|} ∑_{δ ∈ Q(F) \ P(F)} φ_Q(δx) τ̂_Q^P(H_0(δx) − T)`,

where `φ_Q` is the constant term along the unipotent radical `N_Q` of `Q`.

## Source

The operator is the relative truncation of J. Arthur, *An introduction to
the trace formula*, in *Harmonic analysis, the trace formula, and Shimura
varieties*, Clay Math. Proc. 4 (2005), printed p. 73 (volume PDF p. 85),
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`. Arthur uses the sign
`(−1)^{dim 𝔞_Q^P}`, which is the sign `(−1)^{|SP ∖ SQ|}` in the Lean definition.
Lapid uses `(−1)^{dim 𝔞_Q^G}` in *On Arthur's asymptotic inner product formula
of truncated Eisenstein series*, §2, printed p. 312 (volume PDF p. 321),
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`. For fixed `P`, the
dimension identity `dim 𝔞_Q^G = dim 𝔞_Q^P + dim 𝔞_P^G` gives the constant
factor `(−1)^{dim 𝔞_P^G}`, so linearity also holds with Lapid's sign. The
proof is internal to the Lean definition, with the constant term given by
an integral and the coset sum by an unconditional sum (`tsum`).

## Results

- `subgroupConstantTerm_finsetSum_of_isLeftInvariantUnder`: the constant
  term along a closed, smooth, connected unipotent subgroup `U` of `G`
  commutes with finite sums of continuous functions left invariant under
  `U(F)`. Each integrand is integrable on the compact quotient
  `U(F) \ U(𝔸)` (`integrable_subgroupConstantTermIntegrand`), so Mathlib's
  `integral_finsetSum` applies.
- `relativeTruncation_const_mul`: `Λ^{T,P}(c φ) = c Λ^{T,P} φ` for every
  function `φ` and every `c ∈ ℂ`. This needs no hypothesis: integrals and
  unconditional sums commute with multiplication by a constant
  (`integral_const_mul`, `tsum_mul_left`).
- `relativeTruncation_finsetSum`: `Λ^{T,P}(∑_a f_a) = ∑_a Λ^{T,P} f_a`
  pointwise. The `f_a` are continuous and left invariant under the rational
  points `N_Q(F)` of the unipotent radical of every standard parabolic
  `Q ⊆ P`. Proof: exchange the sums over `a` and over `Q`. For fixed `Q`,
  the constant term of the sum is the sum of the constant terms, by the
  first result applied to `N_Q`. Its hypotheses (closed, smooth, connected,
  unipotent) come from `Standard.parabolicStructure`. At fixed `x` the
  coefficient `τ̂_Q^P(H_0(δx) − T)` is nonzero for only finitely many cosets
  `δ` (`relative_tauHat_finite`). The coset sum is therefore a finite sum
  and commutes with the sum over `a`; this step is the private lemma
  `tsum_finsetSum_mul_intCast`.
- `relativeTruncation_linearCombination`: the two results together,
  `Λ^{T,P}(∑_a r_a f_a) = ∑_a r_a Λ^{T,P} f_a`, under the hypotheses of
  `relativeTruncation_finsetSum` on the `f_a`.
- `isLeftInvariantUnder_unipotent_of_isAutomorphicOn`: automorphic
  functions on `P(F) U_P(𝔸) \ G(𝔸)` for the canonical standard parabolic
  family (`StandardParabolicFamily.ofMaximalSplitTorus`) are left invariant
  under `N_Q(F)` for every standard parabolic `Q ⊆ P`. They are left
  invariant under the subgroup `U_P(𝔸) M_P(F)` of the definition of
  `IsAutomorphicOn`, and that subgroup contains the rational points of the
  radical of `Q` (`StandardParabolicFamily.rationalRadicalImage_le_of_le`).
  The radical of `Q` in the family is `Standard.unipotentHom i ν SQ` by
  `Standard.unipotentToParabolic_comp`, since `SQ ⊆ Δ_0`.

Automorphic forms are continuous (the smoothness part of
`IsAutomorphicFunctionOn`). Together with the last result, linearity
therefore applies to finite linear combinations of automorphic forms on
`P(F) U_P(𝔸) \ G(𝔸)`.
