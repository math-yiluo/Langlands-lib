# The formal-degree integral of a conjugated test operator

`Langlands.JacquetLanglands.EllipticCoefficient.exists_conjugatedTestIntegral`
works on a Hausdorff, locally compact and totally disconnected topological
group `G` with center `Z`. Let `ν` be a right-invariant Haar measure on `G`,
`μ` a measure on `G/Z` and `π` an admissible representation. Suppose `d` is
a formal degree of `π` for `μ` in the sense of `IsCentralFormalDegree`
(`Langlands.BaseChange.CentralQuotientFormalDegree`). For a Schwartz–Bruhat
function `f`, a vector `v` and a smooth functional `ℓ`, write
`π(f) = Hecke.integratedAction ν π _ f` and
`Θ(f) = Character.distribution ν π _ f`. The theorem gives a function `a` on
`G/Z` with `a(xZ) = ℓ(π(x)⁻¹ π(f) π(x) v)` and

\[
\int_{G/Z} a\,d\mu = d^{-1}\,\ell(v)\,\Theta(f).
\]

## Proof

`Hecke.TestFunction.commonCompactOpenBiInvariance` gives a compact open
subgroup `K` under which `f` is bi-invariant. The operator `π(f)` factors
through the space `S` of `K`-fixed vectors, which is finite-dimensional by
admissibility (`Hecke.integratedActionToFixed`). Choose a basis `wᵢ` of `S`
and let `λᵢ` be the `i`-th coordinate of the factored operator. Right
invariance of `f` under `K` gives `π(f) π(k)⁻¹ = π(f)` for `k ∈ K`, by
`Character.integratedAction_right_input`
(`Langlands.Representation.Character.TransportProof`); this uses right
invariance of `ν`. Each `λᵢ` is therefore fixed by `K`, hence a smooth
functional. So `π(f) u = ∑ᵢ λᵢ(u) wᵢ` and

\[
\ell\bigl(\pi(x)^{-1}\pi(f)\pi(x)v\bigr) = \sum_i \lambda_i(\pi(x)v)\,\ell(\pi(x^{-1})w_i).
\]

Apply `IsCentralFormalDegree` to `v₁ = v`, `v₂ = wᵢ`, `ℓ₁ = λᵢ` and `ℓ₂ = ℓ`.
Each term descends to an integrable function on `G/Z` with integral
`d⁻¹ ℓ(v) λᵢ(wᵢ)`. The sum `∑ᵢ λᵢ(wᵢ)` is the trace of `π(f)` on `S`, which
equals `Θ(f)` by `Character.distribution_eq_fixedVectors`
(`Langlands.Representation.Character.Basic`).
