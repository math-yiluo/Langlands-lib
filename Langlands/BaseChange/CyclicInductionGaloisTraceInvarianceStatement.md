# Galois conjugates have the same trace on matching tests (statement)

Module `Langlands.BaseChange.CyclicInductionGaloisTraceInvarianceStatement`, namespace
`Langlands.BaseChange`. It contains one proposition definition and no proof:

- `Langlands.BaseChange.CyclicInductionGaloisTraceInvarianceStatement.{u, v, uW}`.

## Statement

Let `F : Type u` be a nonarchimedean local field of characteristic zero and `E : Type v` a
nonarchimedean local field with `[Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]`,
cyclic of degree `d` over `F` with generator `σ₀ : E ≃ₐ[F] E` (`IsCyclicAlgebra σ₀ d`), and let
`m > 0`. The transfer data are those of `CyclicInductionDiscreteSeriesLiftStatement`: a
continuous character `κ : Fˣ →* Circle` whose kernel is the norm subgroup
`LocalClassField.normSubgroup F E`, a basis `b : Module.Basis (Fin d) F E`, and `e₀ ≠ 0` in `E`
with `σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀`.

Let `τ` be an irreducible representation of `GL_m(E)` on a complex vector space `W : Type uW`
with `hτ : IsAdmissible τ`. With the Borel σ-algebras, let `μG` and `μH` be Haar measures on
`GL_{md}(F)` and `GL_m(E)`, let `φ : GL_{md}(F) → ℂ` be any function and `f` a Schwartz–Bruhat
function on `GL_m(E)` such that

- `restrictionEmbedding b m h` is regular semisimple in `GL_{md}(F)` (`IsRegularSemisimple`) for
  every `h` with `f h ≠ 0`, and
- `AreKappaMatching b κ σ₀ e₀ μG μH φ f` holds.

Then for every `j : ℕ` and every admissibility witness `hτj` of
`τ.comp (Matrix.GeneralLinearGroup.map (σ₀ ^ j))`, the representation `h ↦ τ(σ₀^j(h))` with
`σ₀ ^ j` applied to the matrix entries,

`Character.distribution μH (τ.comp (Matrix.GeneralLinearGroup.map (σ₀ ^ j))) hτj f =
Character.distribution μH τ hτ f`.

The conjugate is admissible whenever `τ` is, because `GL_m(σ₀^j)` is a group automorphism that
preserves the compact open subgroups; the statement takes the witness as a hypothesis so that it
can be applied to any proof of admissibility.

## Source

Henniart–Herb 1995, §4.4, Remark 2 (printed p. 149): if `f` on `H = GL_m(E)` matches a function
on `G = GL_{md}(F)`, then the orbital integrals of `f` are invariant under `Gal(E/F)`. The
proposition is the corresponding identity of traces for a matching test:
`trace (τ ∘ g)(f) = trace τ(f)` for `g ∈ Gal(E/F)`, equivalently
`trace τ(f ∘ g⁻¹) = trace τ(f)`, since `trace τ(f ∘ g⁻¹) = trace (τ ∘ g)(f)`.

It is the local identity behind a step of §8.11. The identity (8.10) (printed p. 177) has on
one side a sum of products `∏_{v ∈ S} trace ρ_v(f_v)` of traces against the tests `f_v` at the
places of the finite set `S`, over the cuspidal representations `ρ` of Lemma 8.11, which are
the Galois conjugates of one of them. At the top of printed p. 178 Henniart–Herb note that
`trace τ_v^g(b_v φ_v) = trace τ_v(b_v φ_v)` for `g ∈ Gal(E/F)`, where for `v` outside `S` the
function `b_v φ_v` is the spherical transfer of §8.8, and deduce from (8.10) an equality of
single products of local traces over `S`. This uses that the products for the Galois conjugates
are equal; at `v₀` that is the proposition for the matching test `f_{v₀}`. The factor at `v₀`
is then isolated using `trace τ_v(f_v) ≠ 0` at the other places of `S` (§8.7). In §§8.8–8.11
the tests at `v₀` transform under the centre by a fixed character; the proposition concerns
compactly supported tests, and §8.12 passes from compactly supported matching tests to tests
of that kind by integration over the centre.

## Why it is true

For `γ` in `GL_m(E)` regular in `GL_{md}(F)`, the element `σ₀(γ)` (entrywise) is conjugate in
`GL_{md}(F)` to `γ` through the restriction embedding: `R(σ₀(γ)) = x R(γ) x⁻¹` with `x` the matrix
of the `F`-linear map `v ↦ σ₀(v)` (entrywise) on `E^m`, an element of the normalizer of
`GL_m(E)` in `GL_{md}(F)`; indeed `σ₀(γv) = σ₀(γ)σ₀(v)` gives `x R(γ) = R(σ₀(γ)) x`.
Henniart–Herb show (Lemma 4.3 and its corollary, §4.4 Remarks 1–2) that the transfer factor
times the `κ`-orbital integral of `φ` is invariant under conjugation by this normalizer; the
normalization of `e₀` is what makes this hold. The matching identity then gives equal
orbital integrals of `f` at `σ₀(γ)` and at `γ`. Since `σ₀` preserves every Haar measure of
`GL_m(E)` (it has finite order), the orbital integrals of `f ∘ σ₀^{-j}` at `γ` are those of `f`
at `σ₀^{-j}(γ)`. So `f − f ∘ σ₀^{-j}` is supported in the regular semisimple set and has vanishing
regular orbital integrals. By Harish-Chandra's theorem that the character of `τ` is a locally
constant function on the regular set (characteristic zero) and the Weyl integration formula,
`trace τ(f − f ∘ σ₀^{-j}) = 0`, and `trace τ(f ∘ σ₀^{-j}) = trace (τ ∘ σ₀^j)(f)` by the change of
variables `h ↦ σ₀^j(h)`.

Source: G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, §4.4 Remark 2 and §8.11, printed pp. 149 and 178.
