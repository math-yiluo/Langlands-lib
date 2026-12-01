# The twisted self-pair logarithmic series of a weak induction of a Hecke character

Module `Langlands.Global.Factors.WeakInductionPairLogLimitProof`, namespace
`Langlands.Global.WeakInductionPairLog`. The theorem `weakInductionTwistedPairLogLimit` proves
`Langlands.Global.WeakInductionTwistedPairLogLimitStatement.{uE, uE'}`, at both universes and
with no added hypotheses.
[Target statement](SpectralPairLogLimitStatement.md)

**Statement.** Let `E'/E` be an extension of number fields, `χ` a Hecke character of `E'`, `μ` a
Hecke character of `E` of finite order, and `t` a spectral system of rank `n` over `E` weakly
induced from `χ`. Then there is a finite set `S₀` with the following property. For every finite
`S ⊇ S₀` containing the exceptional set of `t`:

- the terms of the pair logarithmic series of `t` with itself, twisted by `v ↦ μ_v(ϖ_v)`, are
  summable for real `σ > 1`;
- the series divided by `log (1 / (σ - 1))` tends to a natural number `N` as `σ → 1⁺`.

## Route

The statement's Markdown sketches the classical argument. By Mackey's formula and the invariance
of L-functions under induction, the L-function is a product of Hecke L-functions of the
composita `E' · τ(E')`. The Lean proof does not use Weil groups. It uses only the terms with
`k = 1` of the logarithmic series, and replaces the composita by the field factors `K_I` of
`E' ⊗_E E'`. At almost every place `v`, the pairs of degree-one places of `E'` above `v`
correspond to the degree-one places of the `K_I` above `v`. The limit is
`N = ∑_I c_I`, where `c_I ∈ {0, 1}` is the limit of the normalized prime sum of a unitary Hecke
character `ψ_I` of `K_I`.

## Auxiliary results in this module

- `isUnitary_of_hasFiniteOrder`: a Hecke character of finite order is unitary.
- `unitaryPart χ = |χ|⁻¹ χ`, written `CuspidalSatakeBound.normRpow χ (-1) * χ`. It is unitary
  (`isUnitary_unitaryPart`), and its value at a uniformizer is `|χ_w(ϖ_w)|⁻¹ χ_w(ϖ_w)`
  (`unitaryPart_finiteUniformizerValue`).
- `Automorphic.Unramified.comp_ideleClassNorm_finiteUniformizerValue`. Let `K/F` be an extension, `w` a place of `K`
  above `v`, unramified over `F`, and `χ` unramified at `v`. Then
  `(χ ∘ N_{K/F})_w(ϖ_w) = χ_v(ϖ_v)^(f(w|v))`. In the completion at `w`, the image of `ϖ_v` is
  a uniformizer. It differs from `ϖ_w` by a unit, whose local norm is a unit at which `χ_v` is
  trivial. The local norm of the image of `ϖ_v` is `ϖ_v^(f(w|v))`. The proof uses
  `Automorphic.Unramified.finiteComponent_comp_ideleClassNorm`,
  `FiniteExtension.localNorm_algebraMap` and `FiniteExtension.localUnitNorm_integral`.
- `normPull χ ι` is `χ ∘ N` for the extension defined by a ring map `ι : F → K`. It is unitary
  when `χ` is (`isUnitary_normPull`). `ramifiedPlaces ι` is the finite set of places of `K`
  ramified over `F` along `ι` (`finite_ramifiedPlaces`).
- `normPull_finiteUniformizerValue`. Let `ι : F →ₐ[E] K`, and let `u` be a place of `K` of
  inertia degree one over `E`, unramified along `ι`, whose restriction `w` to `F` is a place
  where `χ` is unramified. Then `(normPull χ ι)_u(ϖ_u) = χ_w(ϖ_w)`, since `f(u|w) = 1` by the
  tower formula.
- `primeTerm ψ σ u = ψ_u(ϖ_u) q_u^(-σ)`, of absolute value `q_u^(-σ)` for unitary `ψ`
  (`norm_primeTerm`, `summable_primeTerm`).
- `placesUnder`, `placesOver`, `placesOverEquiv`: the places of `K` outside the places above
  `S` are fibred over the places of `F` outside `S`. `primeSum_placesOver` sums the prime sum
  of `K` first over the places above each `v`.
- `residueCard_above`: `q_u = q_v^(f(u|v))`. `norm_sum_above_sub_le`: in the sum of the prime
  terms over the places `u | v`, those with `f(u|v) ≥ 2` contribute at most `[K : F] q_v^(-2)`.
  Their number is at most `∑_u e f = [K : F]` (`finitePlacesAbove_sum_ramification_inertia`).
- `twist_cancel`: `m (r⁻¹ x) (r⁻¹ y)⁻¹ s = m x y⁻¹ s` for real `r ≠ 0`.

## The characters of the field factors

With `χ₀ = unitaryPart χ`, `pairCharacter χ μ I` is the Hecke character of `K_I`

`ψ_I = (μ ∘ N_{K_I/E}) · normPull χ₀ (inl I) · (normPull χ₀ (inr I))⁻¹`.

It is unitary (`isUnitary_pairCharacter`), because `μ` and `χ₀` are. Let `u` be a place of
`K_I` above `v`, of inertia degree one and unramified over `E`, unramified along `inl I` and
`inr I`. Let `w₁`, `w₂` be its restrictions along `inl I` and `inr I`, and assume `μ` is
unramified at `v` and `χ₀` at `w₁`, `w₂`. Then
`ψ_I(ϖ_u) = μ_v(ϖ_v) χ₀(ϖ_{w₁}) χ₀(ϖ_{w₂})⁻¹` (`pairCharacter_finiteUniformizerValue`).

## Proof of the theorem

1. **Finite sets.** The following data are finite sets of places.
   - From `WeakInductionTraces.exists_traces`: `S₁`, outside which
     `tr(A_v) = ∑_{f(w|v)=1} χ_w(ϖ_w)`, `tr(A_v⁻¹) = ∑_{f(w|v)=1} χ_w(ϖ_w)⁻¹` and
     `|tr(A_v^k)| |tr(A_v^(-k))| ≤ n²`.
   - From `HeckeFunctionalEquation.exists_finset_isUnramifiedAt`: the ramification sets `Aμ` of
     `μ` and `Aχ` of `χ₀`.
   - From `DegreeOnePairs.exists_conductor`: a nonzero integer `d`, and the places containing it.
   - From `HeckePrimeSum.exists_tendsto_primeSum` for each `ψ_I`: a set `T₀ I` and a limit
     `c_I`.
   - The places of each `K_I` ramified over `E`, along `inl I` or along `inr I`.

   `S₀` is the union of `S₁`, `Aμ`, the places of `E` below `Aχ`, the places containing `d`,
   and the places of `E` below the sets of places of the `K_I` just listed. For `v ∉ S ⊇ S₀`
   all the local conditions hold (`hgood`), and `T₀ I` lies in the places of `K_I` above `S`.
2. **Bound and tail.** For `v ∉ S` and `k = m + 1`, the term has absolute value at most
   `n² (q_v^(-σ))^k`, since `|μ_v(ϖ_v)| = 1`. By `HeckePrimeSum.summable_and_norm_sub_le`, the
   terms are summable for `σ > 1`. The series differs from its part with `k = 1` by at most
   `2 n² ∑_v q_v^(-2)`.
3. **The terms with `k = 1`** (`hkey`). For `v ∉ S` the term is
   `μ_v(ϖ_v) tr(A_v) tr(A_v⁻¹) q_v^(-σ)`. Expanding the product gives a sum over the pairs
   `(w₁, w₂)` of degree-one places above `v` of
   `μ_v(ϖ_v) χ(ϖ_{w₁}) χ(ϖ_{w₂})⁻¹ q_v^(-σ)`. By `DegreeOnePairs.placePairEquiv`, this is a
   sum over the pairs `(I, u)`, with `u` a degree-one place of `K_I` above `v`. Here
   `w₁ = u|_{inl}`, `w₂ = u|_{inr}` and `q_u = q_v`. By
   `WeakInductionTraces.exists_norm_finiteUniformizerValue`, `|χ(ϖ_{w₁})| = |χ(ϖ_{w₂})| = N v^(-β)`.
   So the normalizations by `|χ|⁻¹` cancel (`twist_cancel`), and each summand is
   `primeTerm ψ_I σ u`.
4. **Comparison with the prime sums.** By `primeSum_placesOver`, `∑_I primeSum ψ_I (S_I) σ` is
   the sum over `v ∉ S` of `∑_I ∑_{u | v} primeTerm ψ_I σ u`. Here `S_I` is the set of places of
   `K_I` above `S`. By step 3 and `norm_sum_above_sub_le`, this differs from the part of the
   series with `k = 1` by at most `(∑_I [K_I : E]) ∑_v q_v^(-2)`. Hence the series and
   `∑_I primeSum ψ_I (S_I) σ` differ by at most a constant `B`, for every `σ > 1`.
5. **Limit.** Each `primeSum ψ_I (S_I) σ / log (1 / (σ - 1))` tends to `c_I`, since
   `T₀ I ⊆ S_I`. By `HeckePrimeSum.tendsto_div_log_of_norm_sub_le`, the normalized series
   tends to `N = ∑_I c_I`.

## Dependencies

- `Langlands.Global.Factors.WeakInductionPairFactors`: the field factors of `E' ⊗_E E'` and the
  correspondence of degree-one places.
- `Langlands.Global.Factors.HeckePrimeSumLogLimit`: the analytic estimates, and the limit of the
  normalized prime sum of a unitary Hecke character (Jacquet–Shalika II, (4.1), for
  `GL_1 × GL_1`, from the Library's cuspidal pair asymptotics).
- `Langlands.Global.Factors.WeakInductionSpectrumTraces`: the first power traces of `t`.

## Sources

- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic forms
  II*, Amer. J. Math. 103 (1981), §4, (4.1), theorem on printed p. 805 (PDF p. 30). Registered
  `jacquet-shalika-1981-euler-ii`. Used for `GL_1` through
  `HeckePrimeSum.exists_tendsto_primeSum`.
- The comparison of the series with Hecke L-functions of the composita of `E'` with its
  conjugates is the argument sketched in the statement's Markdown, after Neukirch, VII, (10.4).
  The proof here replaces it by the elementary place count of step 3.
