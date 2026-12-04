# Integrals over `Γ \ G(𝔸)` of functions that split in Iwasawa coordinates

Module `Langlands.Global.AdelicIwasawaLeviWeightIntegral`, namespace
`Langlands.Global.AdelicGroupPoints.ParabolicIwasawaMeasure`.

## Purpose

The factorization of the regularized integral `I_Q` of two forms in `𝒜_Q` through the Levi
integral (Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
2011, §7, p.324) integrates over the split component of the Levi subgroup `M_Q` separately from
the rest. This module contains the measure-theoretic step in a general setting: a function on
`Γ \ G(𝔸)` which in the Iwasawa coordinates `G(𝔸) = U(𝔸) M(𝔸) K` is the product of a measurable
integrable function of `H_P(m)` and of a function invariant under the split component of `M`
has an integral that is the product of an integral over `ℝ^n` and of a weighted integral over
`K × Γ_M \ M(𝔸)`.

## Setting

`P = M U` is a parabolic subgroup of `G` over a number field `F`, given by a closed immersion
`p : P → G`, the unipotent radical `iU : U → P` and a Levi subgroup `l : M → P` with
`M × U ≅ P`; `K` is a compact subgroup of `G(𝔸)` and `μ_M` a Haar measure of `M(𝔸)` compatible
with the Haar measure of `G(𝔸)` for the Iwasawa decomposition
(`IsIwasawaCompatibleMeasure`). `Γ` is a subgroup of `G(F) ∩ P(𝔸)`, `Γ_M` a discrete subgroup
of `M(F)` such that the image of `Γ_M` lies in `Γ` and the Levi component of every element of
`Γ` lies in `Γ_M`, and `Δ = Γ ∩ U(𝔸)` is a discrete subgroup of `U(𝔸)` whose chosen fundamental
domain has measure `1` for the normalized Haar measure of `U(𝔸)`. `a : A → M` is a central split
torus with `M(𝔸) = A(𝔸)^+ × M(𝔸)¹`, `f` an additive homeomorphism of the positive points
`A(𝔸)^+` onto `ℝ^n`, and `Y : M(𝔸) → ℝ^n` a measurable function, left invariant under `Γ_M`,
with `Y(n b) = f(b)` for `n ∈ M(𝔸)¹`, `b ∈ A(𝔸)^+`.

## Statement

`integrable_and_integral_quotient_of_levi_weight`. Let `Φ` be a measurable function on `G(𝔸)`,
left invariant under `Γ` and under `U(𝔸)`, such that

`δ_P(m)⁻¹ Φ(m k) = Θ(Y(m)) G₀(k, m)` for `m ∈ M(𝔸)`, `k ∈ K`,

where `δ_P(m)⁻¹` is `inverseModulus`, `Θ` is measurable and integrable on `ℝ^n`, and `G₀` is
jointly measurable, left invariant under `Γ_M` in `m`, with `G₀(k, n b) = G₀(k, n)`. Let `β`
be a measurable function on `ℝ^n` with `∫ β = 1` such that `β(Y(m)) G₀(k, m)` is integrable on
`K × Γ_M \ M(𝔸)` for the product of the Haar probability of `K` and the quotient of `μ_M`. Then
`Φ` is integrable on `Γ \ G(𝔸)` for the quotient of the Haar measure, and

`∫_{Γ \ G(𝔸)} Φ = (∫_{ℝ^n} Θ) · ∫_{K × Γ_M \ M(𝔸)} β(Y(m)) G₀(k, m)`.

## Proof

The theorem combines two results of the Library.

* `integrable_integral_quotient_iff_levi` (module
  `Langlands.Global.AdelicIwasawaDiscreteLeviQuotient`): `Φ` is integrable on `Γ \ G(𝔸)` if and
  only if `(k, m) ↦ δ_P(m)⁻¹ Φ(m k)` is integrable on `K × Γ_M \ M(𝔸)`, and the two integrals are
  equal. By the hypothesis on `Φ` the second function is `Θ(Y(m)) G₀(k, m)`.
* `InducedInnerProductIntegrable.integrable_and_integral_weight_mul` (module
  `Langlands.Global.AdelicLeviQuotientWeightProportionality`): if `β` is measurable with
  `∫ β = 1`, `β(Y) G₀` is integrable, and `Θ` is measurable and integrable on `ℝ^n`, then
  `Θ(Y) G₀` is integrable and its integral is `(∫ Θ)` times the integral of `β(Y) G₀`. The elements of `Γ_M` have norm one because they are rational points
  (`rationalSubgroup_le_normOneSubgroup`).
