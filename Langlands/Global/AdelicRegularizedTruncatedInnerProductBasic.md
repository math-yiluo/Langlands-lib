# Holomorphy and continuation values of the regularized inner product `I_P`

Module `Langlands.Global.AdelicRegularizedTruncatedInnerProductBasic`, namespace
`Langlands.Global.ArthurTruncation`. It supplies separate theorems for the clauses of
`Langlands.Global.RegularizedTruncatedInnerProductBasicStatement`. The sesquilinearity theorem
takes a continuation value for every input pair at the chosen parameter and a common open
region of absolute convergence.

The `ω`-twisted integral `I_P(φ, ψ, τ̂_P, T, ω)` (`twistedTruncatedInnerProduct`) is a finite sum
over the standard parabolic subgroups `Q ⊆ P` of integrals of the form `∫ f(q) e^{ω(H_Q(q))} dq`
over `Q(F) \ G(𝔸)¹`. The abstract module `Langlands.Analysis.Meromorphic.TwistedIntegralContinuation`
treats such sums: it shows they are holomorphic on the interior of their convex region of
absolute convergence, and it proves the uniqueness, openness, holomorphy, gluing and linearity
properties of their continuation values. This module checks the hypotheses of that module for
`I_P`, and proves the linearity of the integrand that the fourth clause needs.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`, §5.2, printed p.320 (PDF p.329). Lapid
states that `I_P` converges for `Re ω` in a suitable cone, has a meromorphic continuation in `ω`,
and defines the regularized inner product as the value of that continuation, after Jacquet–Lapid–
Rogawski (H. Jacquet, E. Lapid, J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc.
12 (1999), 173–240; not consulted here). The proposition `RegularizedTruncatedInnerProductBasicStatement` records the
properties of this regularization that are used in the proof of Lapid's Lemma 5.
Provenance: internal; each proof is a short reduction to the abstract module.

## The height on the quotient (section `Height`)

- `levelProjection_height_rational_mul`: for `J ⊆ Δ_0`, the projection `H_J(x)` of the height
  `H_0(x)` to `𝔞_J` is left invariant under the rational points `P_J(F)`. The difference
  `H_0(a x) − H_0(x)` lies in the coroot span of `J` (`height_sub_mem_parabolicCorootSpan`), and
  the projection to `𝔞_J` kills it (`ArthurRelative.levelProjection_eq_projectionOnto`).
- `levelProjection_height_parabolicNormOne_mul`: the same inside `G(𝔸)¹`, for the subgroup
  `parabolicNormOneSubgroup i ν J`.
- `continuous_realLinearMap_height` and `continuous_complexLinearMap_height` give continuity
  on `G(𝔸)` after applying a real linear form to the height. The perfect pairing for the split
  torus (`isPerfPair_of_isSplitTorus`) and the restriction bijection `hρ` represent a
  real-valued form on `𝔞_0` by a `RealCharacterParameter` of the minimal parabolic. This
  parameter is a real linear combination of rational characters. Tensor-product induction uses
  `continuous_dualEval` and `realParameterPairing_tmul` to prove continuity of its pairing with
  the character dual. The proof composes this pairing with `IsIwasawaCompact.continuous_height`
  using `pair_toA0`. A complex-valued form is treated by taking its real and imaginary parts.
- `measurable_levelProjection_height_out`: for every complex-valued real linear form `ℓ`, the
  function `q ↦ ℓ(H_J(q.out))` on `P_J(F) \ G(𝔸)¹` is measurable. It is the descent of the
  continuous, `P_J(F)`-invariant function `x ↦ ℓ(H_J(x))` (`LeftCosetSpace.lift`,
  `measurable_from_quotient`).

## Continuation (section `Continuation`)

- `twistedPairingIntegrand_eq_mul_cexp`: the integrand of the `Q`-term is the integrand at
  `ω = 0` times `e^{ω(H_Q)}`.
- `isConvexHolomorphicOn_twistedTruncatedInnerProduct` proves that the absolute convergence set
  `{ω | IsTwistedTruncatedInnerProductConvergent …}` is convex in each complex linear coordinate
  system and that `ω ↦ I_P(φ, ψ, τ̂_P, T, ω)` is holomorphic on its interior there
  (`IsConvexHolomorphicOn`). It applies `isConvexHolomorphicOn_sum_integral_mul_cexp` using
  measurability of the linear forms of the projected height from `measurable_levelProjection_height_out`.
- `hasRegularizedTruncatedInnerProduct_iff`: Lapid's continuation values
  (`HasRegularizedTruncatedInnerProduct`) are, by definition, the continuation values
  `HasContinuationValue` of the abstract module, for `J = I_P` and `C` its region of convergence.
- Clause 1, `regularizedTruncatedInnerProduct_eq`: every continuation value at `ω₀` is the
  regularized value `regularizedTruncatedInnerProduct` at `ω₀`
  (`choose_eq_of_hasContinuationValue`).
- Clause 2, `isOpen_preimage_setOf_hasRegularizedTruncatedInnerProduct` and
  `isHolomorphicInCoordinatesOn_regularizedTruncatedInnerProduct`: the set of points with a value
  is open in linear coordinates, and the regularized value is holomorphic in linear coordinates
  there. `V T →ₗ[ℝ] ℂ` is finite-dimensional over `ℂ` because the real cocharacter space of the
  split torus is finite-dimensional.
- Clause 3, `hasRegularizedTruncatedInnerProduct_of_convergent`: if the continuation has a value
  at some point, and the integrals converge absolutely on a set `W ∋ ω₀` open in linear
  coordinates, then `I_P(φ, ψ, τ̂_P, T, ω₀)` is a value of the continuation at `ω₀`
  (`HasContinuationValue.of_mem_isOpen`).

## Sesquilinearity (section `LinearCombinations`)

- `twistedPairingIntegrand_linearCombination`: for `Q` with `Δ_0^Q = SQ ⊆ Δ_0`, the integrand of
  the `Q`-term of `∑_a c_a φ_a`, `∑_b d_b ψ_b` is `∑_{a,b} c_a conj(d_b)` times the integrand of
  `φ_a`, `ψ_b`. The `φ_a` and `ψ_b` are continuous and left invariant under the rational points
  `N_R(F)` of the unipotent radical of every standard parabolic `R ⊆ Q`. The proof is
  `relativeTruncation_linearCombination` (module
  `Langlands.Global.ArthurRelativeTruncationFiniteSum`) for `Λ^{T,Q}`, then expansion of the
  product.
- Clause 4, `hasRegularizedTruncatedInnerProduct_linearCombination`: let `φ_a`, `ψ_b` be finite
  families as above, invariant for every `R ⊆ P`, such that every pair `φ_a`, `ψ_b` has the
  continuation value `v_{ab}` at `ω₀`. Suppose also that the integrals of all pairs converge
  absolutely on a common nonempty set `W` open in linear coordinates. Then `∑_a c_a φ_a`,
  `∑_b d_b ψ_b` have the continuation value `∑_{a,b} c_a conj(d_b) v_{ab}` at `ω₀`.
  Proof: on `W` the integrands of the combination are finite sums of integrable functions, so
  the combination converges there, and its integral is `∑_{a,b} c_a conj(d_b)` times the
  integrals of the pairs (`integral_finsetSum`, `integral_const_mul`). Then apply
  `hasContinuationValue_sum₂`.
- `hasRegularizedTruncatedInnerProduct_linearCombination_of_isAutomorphicOn`: the same for
  automorphic forms on `P(F) U_P(𝔸) \ G(𝔸)` for the canonical standard parabolic family. They are
  continuous, and left invariant under `N_R(F)` for every `R ⊆ P` by
  `isLeftInvariantUnder_unipotent_of_isAutomorphicOn`.

The common region `W` is needed. Each continuation value of a pair comes with its own open set
of convergence, and nothing in the other hypotheses of clause 4 makes these sets meet. Lapid
states (§5.2) that the integrals converge for `Re ω` in a suitable cone; this module does not
prove such convergence.
