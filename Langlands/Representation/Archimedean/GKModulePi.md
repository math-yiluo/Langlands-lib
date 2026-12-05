# Finite products of `(𝔤, K)`-modules and the action of `𝔨` on orbit spans

The module `Langlands.Representation.Archimedean.GKModulePi` collects elementary facts about
`(𝔤, K)`-modules of a Harish-Chandra pair `P` (`HarishChandraPair K L`), in the sense of the
Library's `HarishChandraPair.IsGKModule`: every vector is `K`-finite, matrix coefficients
`k ↦ ℓ(k v)` are continuous, along a tangent curve `γ` with tangent vector `X` the function
`t ↦ ℓ(γ(t) v)` has derivative `ℓ(X v)` at `0`, and `k (X v) = (Ad k X)(k v)`. All vector
spaces are over `ℂ`.

## Products

Let `(V_i)` be a family of modules indexed by `ι`.

- `piRepresentation ρ` is the action of `K` on `∀ i, V i` by `(k v)_i = ρ_i(k) v_i`, and
  `piLieAction π` is the Lie action `(X v)_i = π_i(X) v_i`. The lemmas
  `piRepresentation_apply` and `piLieAction_apply` record these formulas.
- `piMapCoefficientIntertwiners f`: componentwise coefficient intertwiners `f_i : V_i → W_i`
  (maps commuting with both actions, `coefficientIntertwiners`) give the coefficient
  intertwiner `(v_i) ↦ (f_i v_i)` of the products.
- `isFiniteVector_pi`: for finite `ι`, a vector whose components are `K`-finite is `K`-finite.
  Its orbit span lies in the sum of the images of the components' orbit spans under the
  inclusions `V_i → ∀ i, V i`.
- `IsFiniteVector.pi_apply`: each component of a `K`-finite vector is `K`-finite, since the
  projection to `V_i` is an intertwining map.
- `IsGKModule.pi`: for finite `ι`, if every `(ρ_i, π_i)` is a `(𝔤, K)`-module, then so is the
  product. A linear functional `ℓ` on the product is the finite sum of its restrictions to the
  factors, so continuity and the derivative condition follow from those of the factors
  (a finite sum of continuous functions, and `HasDerivAt.fun_sum`). Finiteness is
  `isFiniteVector_pi`, and the covariance condition holds componentwise.

## Elements of `𝔨` and orbit spans

Here `P` is compatible (`HarishChandraPair.IsCompatible`), so the tangent vectors of curves
span `𝔨` over `ℂ`.

- `IsGKModule.lie_mem_orbitSpan`: in a `(𝔤, K)`-module, `X v` lies in the span of the orbit
  `K v` for every `X ∈ 𝔨`. For a tangent vector `Y` of a curve `γ`, suppose `Y v` is not in
  the orbit span. Choose a linear functional `ℓ` vanishing on the orbit span with
  `ℓ(Y v) ≠ 0` (`Submodule.exists_dual_map_eq_bot_of_notMem`). The function `t ↦ ℓ(γ(t) v)`
  is identically zero, so its derivative `ℓ(Y v)` at `0` is zero, a contradiction. The general
  case follows by linearity, since `𝔨` is spanned by tangent vectors.
- `IsGKModule.exists_monic_aeval_sum_sq_eq_zero`: for finitely many `Y_j ∈ 𝔨`, every vector
  `v` is killed by a monic polynomial in `∑_j π(Y_j)²`. The orbit span `W` of `v` is
  finite-dimensional, and by the previous lemma (applied to each vector of `W`, whose orbit
  span lies in `W`) it is stable under every `π(Y_j)`. The minimal polynomial of the
  restriction of `∑_j π(Y_j)²` to `W` is monic and kills `v`.

## Provenance

The `(𝔤, K)`-module axioms are those encoded by the Library's `HarishChandraPair.IsGKModule`;
its page `HarishChandraPair.md` compares them with Knapp and Vogan, *Cohomological Induction
and Unitary Representations*, (1.86). The statements here are derived: direct products of
finitely many modules, and the standard fact that the differentiated action of `𝔨` preserves
the finite-dimensional `K`-stable span of an orbit. The second lemma is meant for the Casimir
operator of a compact group, which is, up to sign, a sum of squares of elements of `𝔨`.
