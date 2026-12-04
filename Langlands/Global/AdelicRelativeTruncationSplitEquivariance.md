# Relative truncation of forms with a central exponent

Module `Langlands.Global.AdelicRelativeTruncationSplitEquivariance`, namespace
`Langlands.Global.ArthurTruncation`.

## Purpose

The integral `I_Q` of two automorphic forms `φ`, `ψ ∈ 𝒜_Q` on which the split component `A_Q`
acts by characters factors through the Levi integral `I^{M_Q}`
(`RegularizedTruncatedInnerProductFactorizationStatement`; Lapid, *On Arthur's asymptotic inner
product formula of truncated Eisenstein series*, 2011, §7, p.324, evaluates the signed summands
of `J_1(T, ω)` in this way for constant-term contributions of Eisenstein series). The computation
uses that the relative truncations `Λ^{T,R} φ`, `R ⊆ Q`, transform under `A_Q` by the same
character as `φ`. Lapid does not state this; the module proves it. The statement is internal.

Throughout, `𝓕` is the canonical standard parabolic family
`StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`, and `R ⊆ Q` are the standard parabolic
subgroups with `Δ_0^R = SR ⊆ SQ = Δ_0^Q`.

## Result

* `relativeTruncation_splitComponent_mul_of_eigen`. Let `φ` be a continuous function on
  `U_Q(𝔸) M_Q(F) \ G(𝔸)`, `a` a point of the positive split component `A_Q`
  (`positiveSplitComponent`), read in `G(𝔸)`, and `c ∈ ℂ` with `φ(a g) = c φ(g)` for all
  `g ∈ G(𝔸)`. Then for every truncation parameter `T` and every `y ∈ G(𝔸)`,

  `Λ^{T,R} φ(a y) = c · Λ^{T,R} φ(y)`.

  Proof. `Λ^{T,R} φ(x)` is the alternating sum over the standard parabolic subgroups `S ⊆ R` of
  `∑_{δ ∈ S(F) \ R(F)} φ_S(δ x) τ̂_S^R(H_0(δ x) − T)` (`relativeTruncation`).

  1. The point `a` is the image of a point `b` of the positive split component `A_R`
     (`StandardParabolicFamily.exists_positiveSplitComponent_lift`, module
     `Langlands.Global.AdelicNestedSplitComponents`, because `A_Q ⊆ A_R`).
  2. For every `S ⊆ R` and `δ ∈ R(F)`,
     `φ_S(δ b y) τ̂_S^R(H_0(δ b y) − T) = φ_S(b δ y) τ̂_S^R(H_0(δ y) − T)`
     (`relativeTruncation_term_splitComponent`, module
     `Langlands.Global.AdelicRelativeTruncationSplitOrbit`).
  3. The constant term along `S` commutes with left translation by `a` on functions invariant
     under `U_Q(𝔸)` (`StandardParabolicFamily.constantTerm_unnormalizedAction_of_radicalInvariant`,
     module `Langlands.Global.AdelicConstantTermSplitComponent`) and is linear, so
     `φ_S(a w) = c φ_S(w)` for all `w`.
  4. Hence every term of the sum for `Λ^{T,R} φ(a y)` is `c` times the corresponding term for
     `Λ^{T,R} φ(y)`; the scalar is taken out of the sums (`tsum_mul_left`).
