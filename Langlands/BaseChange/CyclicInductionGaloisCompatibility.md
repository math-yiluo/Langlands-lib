# Galois-invariant test functions satisfy the transfer condition of cyclic induction

Lean module: `Langlands.BaseChange.CyclicInductionGaloisCompatibility`.

Let `E/F` be a finite extension of nonarchimedean local fields, with `F` infinite (in the
application `F` has characteristic zero), `σ : E ≃ₐ[F] E` with `IsCyclicAlgebra σ d`, `0 < m`,
`κ : Fˣ →* Circle` with kernel `LocalClassField.normSubgroup F E`,
`b : Module.Basis (Fin d) F E`, and `e₀ ≠ 0` with `σ e₀ = (−1)^{m(d−1)} e₀`. Write
`ι = restrictionEmbedding b m`. The main theorem is

`isKappaTransferCompatible_of_entrywiseAut`: if `f : GL_m(E) → ℂ` satisfies
`f(σ(h)) = f(h)` for all `h` (entrywise action, `entrywiseAut σ m`) and `f(h) ≠ 0` implies that
the characteristic polynomial of `h` is irreducible over `E`, then
`IsKappaTransferCompatible b κ σ e₀ μH f` holds for every Haar measure `μH` on `GL_m(E)` (Borel
σ-algebras on `GL_m(E)` and `GL_{md}(F)`).

`IsKappaTransferCompatible` is the condition of Henniart–Herb, *Automorphic induction for GL(n)
(over local non-archimedean fields)*, Duke Math. J. 78 (1995), Theorem 3.8 (ii): whenever
`ι γ` is regular semisimple, `ι γ' = x⁻¹ (ι γ) x` with `x ∈ GL_{md}(F)`, and the centralizer and
quotient measures at `γ` and `γ'` correspond (the image of `μT'` in `GL_{md}(F)` is the image of
`μT` conjugated by `x`, and `ν`, `ν'` are compatible with `μH/μT`, `μH/μT'`), then
`Λ(f, γ') = Δ(γ') Δ(γ)⁻¹ κ(det x)⁻¹ Λ(f, γ)`, with `Λ` the orbital integral and `Δ` the
transfer factor `inductionTransferFactor b κ σ e₀`. The argument follows the conjugacy analysis
of Henniart–Herb, §8.12 (printed p. 178): it replaces the source's disjoint-translate test
function by an arbitrary Galois-invariant one, and checks the measure normalisations explicitly.

## Transport along automorphisms of `GL_n(K)`

For a topological group automorphism `α` of `G = GL_n(K)` and `γ ∈ G`, write `G_γ` for the
centralizer of `γ`. The orbit quotient `LeftQuotient (glCentralizer γ)` is the space of right
cosets `G_γ \ G`: `a` and `c` represent the same point when `c a⁻¹ ∈ G_γ`, and the orbital
integrand `a ↦ f(a⁻¹ γ a)` is constant on each coset `G_γ a`.

* `mem_glCentralizer_map_iff`: `α` maps the centralizer of `γ` onto that of `α γ`;
  `glCentralizerMap α γ` is the resulting isomorphism of topological groups `t ↦ α t`, and
  `glOrbitQuotientMap α γ` is the induced homeomorphism `G_γ \ G → G_{α γ} \ G`, which sends
  `G_γ a` to `G_{α γ} α(a)` (`glOrbitQuotientMap_mk`).
* `isCompatible_glCentralizerMap`: if `μ.map α = μ` and `ν` is compatible with `μ / μT`, then
  the image of `ν` is compatible with `μ` and the image of `μT`. This specializes the Library's
  `isCompatible_map_equiv`; the instance `isMulRightInvariant_map_glCentralizerMap` records the
  right invariance of the image of `μT`.
* `orbitalIntegral_glOrbitQuotientMap`: the orbital integral of `f` at `α γ` for the image
  measure equals the orbital integral of `f ∘ α` at `γ`.

## Auxiliary facts

* `commute_of_mem_glCentralizer_of_isRegularSemisimple`: the centralizer of a regular
  semisimple element is commutative; its elements are polynomials in the element
  (`regularMatrixCentralizerAlgebra`).
* `apply_entrywiseAut_pow_of_invariant`: a `σ`-invariant function is `σ^e`-invariant.
* `orbitalIntegral_eq_zero_of_charpoly`: if `f` vanishes at elements with reducible
  characteristic polynomial and that of `γ` is reducible, every orbital integral of `f` at `γ`
  is `0` (conjugate elements have the same characteristic polynomial).

## Proof of the main theorem

Fix `x, γ, γ'` and the measures as in the condition.

1. **Reducible case.** If `charpoly γ` is reducible, so is `charpoly γ'`: otherwise
   `exists_conj_entrywiseAut_of_restriction_conj` (module
   `Langlands.BaseChange.CyclicInductionGaloisConjugacy`), applied with the roles of `γ` and `γ'`
   exchanged, makes `γ` conjugate to some `σ^e(γ')`, whose characteristic polynomial is
   irreducible. Both orbital integrals vanish.
2. **Irreducible case.** The same theorem gives `e` and `k ∈ GL_m(E)` with
   `γ' = k⁻¹ σ^e(γ) k`. Let `α` be the entrywise action of `σ^e`
   (`TwistedVanDijk.entrywiseContinuousAut`), which preserves `μH`
   (`TwistedVanDijk.map_entrywiseAut_eq`). First transport `(μT, ν)` along `α`: on the
   centralizer by `t ↦ α t` (`glCentralizerMap`), on the quotient by
   `G_γ a ↦ G_{α γ} α(a)` (`glOrbitQuotientMap`). Then transport along conjugation by `k`
   (`isCompatible_map_twistedConj`, `twistedOrbitalIntegral_map_conj`): on the centralizer of
   `α γ` by `t ↦ k⁻¹ t k`, on the quotient by `G_{α γ} a ↦ G_{γ'} k⁻¹ a`. This gives measures
   `(μT₂, ν₂)` at `γ'` with `ν₂` compatible with `μH / μT₂` and
   `Λ(f, γ'; ν₂) = Λ(f ∘ α, γ; ν) = Λ(f, γ; ν)` by invariance of `f`.
3. **The measures agree.** Let `S = restrictionGaloisUnit b σ^e m` and `K = ι k`, so that
   `ι(σ^e(h)) = S (ι h) S⁻¹`. From `ι γ' = x⁻¹ (ι γ) x` one gets that `c = x K⁻¹ S` centralizes
   `ι γ`. The centralizer of `ι γ` is commutative (regular semisimple) and contains `ι` of the
   centralizer of `γ` (`glCentralizer_map_restrictionEmbedding`), so for `t` in the centralizer
   of `γ` the image of `t` in `GL_{md}(F)` under the transport of step 2 is
   `K⁻¹ S (ι t) S⁻¹ K = x⁻¹ (ι t) x`. Hence `μT₂` and `μT'` have the same image under the closed
   embedding `ι` (`isClosedEmbedding_restrictionEmbedding`), so `μT₂ = μT'`
   (`MeasurableEmbedding.comap_map`) and then `ν₂ = ν'` by uniqueness of compatible quotient
   measures (`IsCompatible.unique`).
4. **The factors.** `Δ(γ') = κ(ε)^e Δ(γ)` with `ε = (−1)^{m(d−1)}`
   (`inductionTransferFactor_conj`, `inductionTransferFactor_entrywiseAut_pow`), and
   `Δ(γ) ≠ 0` (`inductionTransferFactor_ne_zero`). Writing
   `det x = det(c) · det(S)⁻¹ · det(K)`: `κ(det c) = 1`
   (`kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding`), `det K` is a norm from `E`
   (`determinant_restrictionEmbedding`) so `κ(det K) = 1`, and `det S = ε^e`
   (`determinant_restrictionGaloisUnit`). Since `ε⁻¹ = ε`, `κ(det x) = κ(ε)^e`, and the
   identity `Λ(f, γ') = Δ(γ') Δ(γ)⁻¹ κ(det x)⁻¹ Λ(f, γ)` follows.
