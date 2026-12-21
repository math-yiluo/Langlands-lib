# Uniqueness of the value of a normalized same-Levi family

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3,
pp. 82–83: \(R_{P'|P}(\pi,\psi) = R_{P'|P}(\pi_0,\psi_0)\) is the value at
\(\lambda = 0\) of the meromorphic family (2.3.8), which Proposition 2.3.1 shows to be
analytic at purely imaginary \(\lambda\). The statement records that this value
is determined by the meromorphic family. That is the uniqueness of analytic
continuation, here in the compact picture of the Library's model of induction.

## Statement

`NormalizedValueUniqueStatement.{u, v, w} : Prop` quantifies over a locally
compact non-archimedean group `G`, a complex vector space `V`, a complex normed
space `Λ`, a subgroup `M`, a subgroup `K`, a set `S : Set (LeviParabolic M)`,
a family `π : Λ → Representation ℂ M V`, families `J : ∀ s, SameLeviFamily M (π s)`,
scalars `r : Λ → LeviParabolic M → LeviParabolic M → ℂ`, a parameter `s₀` and a
family `R : SameLeviFamily M (π s₀)`. It asserts that if

1. every `g : G` is `p * k` with `p ∈ Q.P` and `k ∈ K`, for every `Q` in `S`;
2. `Q.HasFlatExtensions K π` for every `Q` in `S` (module
   `Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation`);
3. `SameLeviFamily.IsNormalizedValue K S π J r s₀ R`;

then `SameLeviFamily.normalizedValue K S π J r s₀ Q Q' = R Q Q'` for all `Q, Q'`
in `S` (module `Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue`).

## Notes

- Why the statement holds. Take two values `R₁, R₂`, with holomorphic families
  `R'₁, R'₂` near `s₀`. Each `R'ᵢ` agrees with `r_s⁻¹ J_s` on an open set `Oᵢ` that
  is dense in a neighbourhood of `s₀`, so `O₁ ∩ O₂` meets every neighbourhood of
  `s₀`. Fix a flat family `f_s` of sections of `I_Q(π_s)`. Near `s₀`, both
  `(R'ᵢ)_s f_s` restricted to `K` are finite combinations of fixed vectors whose
  coefficients are continuous at `s₀`. They agree on `O₁ ∩ O₂`, hence at `s₀`.
  Hypothesis 1 extends the equality from `K` to the group, and hypothesis 2
  reaches every section at `s₀`.
- The scalars `r` play no role beyond the definition of the normalized family. In
  particular their nonvanishing is not assumed.
