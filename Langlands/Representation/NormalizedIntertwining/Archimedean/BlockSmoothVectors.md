# Block functions as smooth vectors of the right regular representation

Throughout, `R : RealReductiveGroup (Matrix (Fin n) (Fin n) F) (GeneralLinear n F)` is a real
reductive group structure on `GL_n(F)`, `F = ℝ` or `ℂ`, with
`hK : ∀ g, g ∈ R.maximalCompact ↔ g ∈ unitaryCompact F n` and `hU : ∀ g, R.toUnits g = g`
(as for the Library's `glReal n` and `glComplex n`, see the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.BlockHarishChandra`). A block
`b : Block F n` is a space `b.space` of smooth functions on `GL_n(F)` stable under the right
derivatives `rightDerivative X`, `X ∈ 𝔤𝔩_n(F)`, and `b.KFinite` its `K`-finite part.

The module realizes `b.KFinite` inside the Harish-Chandra space `harishChandraSpace R π'` of the
right regular representation `π' = rightRegularFrechet (GeneralLinear n F)` on
`C(GL_n(F), ℂ)` (module `Langlands.Representation.RealReductive.RightRegularFrechet`).

## Declarations

- `tendsto_diffQuot_compactOpen`: for continuous `f`, `φ` on a topological group and a
  continuous curve `E` with `E(0) = 1`, if `s ↦ f(p E(s))` has derivative `φ(p E(t))` at every
  `t`, for every `p`, then `t⁻¹ (f(· E(t)) − f) → φ` uniformly on compact sets. Proof: on a
  compact set, `φ(p E(s))` is uniformly within `ε/2` of `φ(p)` for small `s`, by continuity and
  compactness (`IsCompact.eventually_forall_of_forall_eventually`), and the mean value
  inequality applied to `s ↦ f(p E(s)) − s φ(p)` bounds the difference quotient error by `ε/2`.
- `hasDerivAt_mul_exp`: for smooth `f` and `Y ∈ R.lieAlgebra`, the derivative of
  `s ↦ f(p exp(sY))` at `t` is `(rightDerivative Y f)(p exp(tY))`. The exponential of `R` is
  the matrix exponential (`R.coe_toUnits_exp` with `hU`), and the chain rule for the extension
  of `f` to the invertible matrices (`unitsExtension`) gives the claim, using that `Y` commutes
  with `exp(tY)`.
- `subset_smoothVectorsFrechet`: in any Fréchet representation, a set of vectors whose
  derivatives along every `X ∈ 𝔤` exist and stay in the set consists of smooth vectors
  (`smoothVectorsFrechet`), by induction on lists of iterated derivatives.
- `hasLieDerivativeFrechet_rightRegular`, `mem_smoothVectorsFrechet_rightRegular`,
  `lieDerivativeFrechet_rightRegular`: for a space `V` of smooth functions stable under right
  derivatives, every function of `V` is a smooth vector of `π'`, and its derivative in `π'`
  along `Y` is `rightDerivative Y f`. These combine the two previous items, with
  `E(s) = exp(sY)`.
- `kFinite_mem_kFiniteVectors_rightRegular`: a continuous function whose right translates by
  `unitaryCompact F n` span a finite-dimensional space is a `K`-finite vector of `π'` for
  `R.maximalCompact` (by `hK` the two groups have the same elements).
- `Block.toRegular R hK hU b : b.KFinite →ₗ[ℂ] harishChandraSpace R π'`, sending a function to
  itself, with `Block.toRegular_injective`, `Block.toRegular_gkRep`
  (`toRegular (b.gkRep k v) = π'(k) (toRegular v)` for `k ∈ R.maximalCompact`, through
  `toUnitaryMatrix`) and `Block.toRegular_gkLie`
  (`toRegular (b.gkLie (1 ⊗ Y) v) = lieDerivativeFrechet R π' Y (toRegular v)`, through
  `complexInclusion`).
- `compactIntegralCLM μK ξ`, `orbitIntegralCLM μK y ξ`, `orbitFunctionalCLM μK θ`: for a finite
  measure `μK` on `K`, the functionals `ψ ↦ ∫_K ξ ψ`, `φ ↦ ∫_K ξ(k) φ(y k) dk` and the orbit
  functional `Λ_θ = ∑_y ∫_K θ(y)(k) φ(y k) dk` as continuous linear functionals, on `C(K, ℂ)`
  with the sup norm (bound `‖ξ‖ μK(K)`) and on `C(GL_n(F), ℂ)` with the compact-open topology
  (restriction to the compact orbit `y K` is continuous). `orbitFunctionalCLM_apply` identifies
  `orbitFunctionalCLM μK θ φ` with `orbitFunctional μK θ φ` of the module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficients`.

## Use

These are the hypotheses on the second representation in the determination of coefficients,
part (b) of `Langlands.RealReductive.AnalyticMatrixCoefficientStatement`, which the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficientReductionProof`
applies with `π' = rightRegularFrechet`, `T` built from `Block.toRegular` and `ℓ' = Λ_θ`.
