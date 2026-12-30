# The geometric and spectral sides of Kottwitz's (5.1)–(5.3) on the Harris CM tower

> **Historical CM chart.** The comparison in `CMHarrisKottwitzLefschetzGeometricSideStatement` uses the original index. At `vθ` on the normalized tower use `θ.comp (starRingEnd ℂ)` for the spherical test. The regular-support theorem has a distinct hypothesis and the transported index. See [CM place and frame conventions](../../../../notes/harris/cm-frame-frobenius-conventions.md).

Module `Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSides`, namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`. It contains two propositions,
which it states and does not prove:

- `CMHarrisKottwitzLefschetzGeometricSideStatement`: the Lefschetz number of a Hecke
  correspondence twisted by a power of Frobenius is `|ker¹(ℚ, G)|` times the geometric side of
  the trace formula (4.1);
- `CMHarrisKottwitzSpectralSideStatement`: the alternating trace of a Hecke element composed
  with a spherical function at `p₀` is `N · |ker¹(ℚ, G)|` times the same geometric side.

Together with the archimedean factor `N_∞ = n` (`KottwitzReal.HarrisArchimedeanFactorStatement`)
and the real test functions (`KottwitzReal.HarrisKottwitzRealTestsStatement`) they give
`CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement`. The real test functions supply an
archimedean function `f_∞` with Kottwitz's stable orbital integrals and the traces
`ep(π_∞ ⊗ ξ) / N_∞`. The geometric side, at that `f_∞` and `f_j`, gives `μ_H` and `Γ` with
`ι(Lef) = |ker¹(ℚ, G)| · Γ.value`, `Lef` the Lefschetz number; the spectral side with `f = f_j`,
`N = N_∞` and the same `μ_H` and `Γ` gives `ι(tr(h ∘ f_j)) = N_∞ · |ker¹(ℚ, G)| · Γ.value`. With
`N_∞ = n` this is `ι(n · Lef) = ι(tr(h ∘ f_j))`, and `ι` is injective. This implication is
`RightFrame.CMHarrisKottwitzMatchedHeckeFrobeniusTraceReductionStatement`, proved by
`RightFrame.cmHarrisKottwitzMatchedHeckeFrobeniusTraceReduction` in the module
`HarrisTaylorCMKottwitzTraceSidesReduction`.

## Notation

The parameter telescope (the data `D`, `C`, the premises from `preservation` to `htor`, the
representability `q`, the coefficient field `K`, `ρ`, `existence`, `geometry`, `hRigid`, the
small level `U`), the universes `wS`, `wR` and the local notations `derivedInstances(ℓ)`,
`vθ`, `frobAt`, `heckeGaloisTrace` and `localTrace` are those of
`HarrisTaylorCMKottwitzMatchedHeckeTrace`. `K_U` is the ordinary level of `U` and `N^i_λ` the
space of `K_U`-fixed vectors of `H^i(S, W)_λ ⊗_{K_λ} K_λ`. Two further local notations:

- `finiteTest(ι, s, c, f)` is the finite-adelic test function `h * (f ⊗ 1_{K^{p₀}})`, that is
  `KottwitzGlobal.heckeConvolution ι h (KottwitzGlobal.splitLocalTest _ p₀ K^{p₀} f)`, where
  `h = ∑_{g ∈ s} c(g) [K_U g K_U]` is the Hecke element over `K_λ`
  (`levelHeckeCombination`) and `ι : K_λ → ℂ`;
- `hasseKernelCard` is `|ker¹(ℚ, G)|`, the cardinality `Nat.card` of
  `GroupScheme.NumberFieldHasseKernel ℚ D.rationalGroupScheme` (zero if that set is infinite).

In the Harris CM setting `A_G(ℝ)⁰` is the group of positive real scalars, and the quotient
`A_G(ℝ)⁰ \ G(𝔸)` is realized as `G₁ × G(𝔸_f)` (`KottwitzGlobal.QuotientPoints`);
`KottwitzGlobal.IsProductHaar` and `KottwitzGlobal.GeometricSide` with its `value` are described
in `Langlands/Shimura/PEL/HarrisKottwitzGeometricSide.md`. The value is
`∑_γ vol(Γ_γ \ C_γ) O_γ(f_∞ ⊗ φ)`, with `C_γ` the centralizer of `γ` in `G₁ × G(𝔸_f)` and `Γ_γ`
its intersection with the image of `G(ℚ)`. Each term does not depend on the measure chosen on
`C_γ`. Both propositions assume that every nonzero element of `A` is a unit, so `G/A_G` is
anisotropic and `A_{G_γ} = A_G` for every semisimple `γ ∈ G(ℚ)`. Rescaling the real component
by a positive scalar then identifies `C_γ` with `G_γ(𝔸)¹` and `Γ_γ` with `G_γ(ℚ)`; transporting
the canonical (Tamagawa) measure, the volume is the Tamagawa number `τ(G_γ)`, and the value is
the geometric side
`∑_γ τ(G_γ) O_γ(f_∞ ⊗ φ)` of Kottwitz's (4.1) for `μ_H` (see
`HarrisKottwitzGeometricSide.md`).

The real objects `normOne`, `TestFunction`, `packetAverage`, `HasStableOrbitalValues`,
`HasCentralCharacter`, `RealRepresentation`, `HasTrace` and `eulerPoincare` are those of
`Langlands.Shimura.PEL.HarrisKottwitzRealTests`.

In both propositions a field embedding `ι : K_λ → ℂ` makes `ℂ` a `K`-algebra through
`K → K_λ → ℂ`; with it `ξ = ℂ ⊗_K W` is a complex coefficient system. The archimedean function
is `f_∞ = packetAverage D fInf`, the average of a nonempty family `fInf : Fin m → TestFunction`
of real test functions transforming under the positive scalars by `χ`, where `χ` is the central
character of `ξ` on `Z(ℝ)`. `HasStableOrbitalValues D C ρ μ₁ f_∞` says that its stable orbital
integrals, for a Haar measure `μ₁` on `G₁`, are those of Kottwitz's Lemma 3.1: zero off the
elliptic classes and `e(γ) tr ξ(γ) / vol` on them.

## `CMHarrisKottwitzLefschetzGeometricSideStatement`

Assume every nonzero element of `A` is a unit, `3 ≤ n` or there is a real place other than
the distinguished one, and `ρ` is irreducible over `K̄`. For every finite `s ⊆ G(𝔸_f)` and
`c : G(𝔸_f) → K`, defining `h = ∑_{g ∈ s} c(g) [K_U g K_U]`, there is a finite set `S` of primes
with the following property. Take

- a prime `p₀ ∉ S` unramified in `F`;
- an unramified chart `c'` at `p₀` and a subgroup `K^{p₀}` with `hsplit : K_U = L_p × K^{p₀}`,
  where `L_p` is the level of `c'`;
- `θ : ℂ → ℚ̄_{p₀}` and `j > 0`;
- a test datum `T : KottwitzLocal.TestDatum c' θ C.hodgeFunction j` and a spherical base change
  `B` for `T` with `KottwitzLocal.StableOrbitalMatchingIdentity B`;
- a coefficient place `λ` above `ℓ ≠ p₀` and a field embedding `ι : K_λ → ℂ`;
- a character `χ` of `Z(ℝ)` which is the central character of `ξ`, a Haar measure `μ₁` on
  `G₁`, and a nonempty family `fInf` of real test functions for `χ` whose average `f_∞` has
  `HasStableOrbitalValues D C ρ μ₁ f_∞`.

Then there are a measure `μ_H` on `G₁ × G(𝔸_f)` with `IsProductHaar μ₁ K_U μ_H` and
representatives and measures `Γ : GeometricSide μ_H f_∞ φ` for `φ = finiteTest(ι, s, c, B.fj)`
such that

`ι(∑_{i ≤ 2(n−1)} (−1)^i tr(h_λ ∘ Φ_v^j | N^i_λ)) = |ker¹(ℚ, G)| · Γ.value`,

with `Φ_v` the chosen geometric Frobenius at `v = vθ` (the trace is `heckeGaloisTrace`).

Origin (Kottwitz 1992, printed pp. 658–662). For a single copy `S_K` of the canonical model,
Kottwitz's (5.1) writes the Lefschetz number as a sum over the stable classes `γ₀` and pairs
`(γ, δ)` of `O_γ(h^{p₀}) TO_δ(φ_j)`. The moduli scheme of the Harris tower is the disjoint union
of `|ker¹(ℚ, G)|` copies of the canonical model: Kottwitz, *Points on some Shimura varieties
over finite fields*, J. Amer. Math. Soc. 5 (1992), §8, printed p. 400, where (19.5) on printed
p. 442 is the count on the moduli scheme and (19.6) the count on one copy; see also
`HarrisTaylorCMKottwitzHeckeTraceInputs.md`. This gives the factor `|ker¹(ℚ, G)|`. The local
identity `StableOrbitalMatchingIdentity B` and the stable orbital integrals of `f_∞` (Lemma 3.1)
turn the count into the global stable sum (5.2),
`τ(G) ∑_{γ₀} SO_{γ₀}(h^{p₀} f_j f_∞)`, and Lemma 4.1 identifies that with the left side of (4.1),
the geometric side `∑_γ τ(G_γ) O_γ(f_∞ ⊗ φ)` with `μ_H`. In this argument `S`
contains the primes at which `h` is not of the form `h^{p₀} ⊗ 1_{L_p}`; outside such primes
`φ = h^{p₀} ⊗ f_j`.

The proposition asserts the existence of one choice of `μ_H` and `Γ`; the spectral side below
holds for all choices.

## `CMHarrisKottwitzSpectralSideStatement`

Assume every nonzero element of `A` is a unit. Take

- `s` and `c` as above, defining `h`;
- a prime `p₀`, a subgroup `L_p ⊆ G(ℚ_{p₀})` and `K^{p₀}` with `hsplit : K_U = L_p × K^{p₀}`,
  and a rational bi-`L_p`-invariant Hecke element `f ∈ H(G(ℚ_{p₀}), L_p)`;
- a coefficient place `λ` of `K` (above any `ℓ`) and a field embedding `ι : K_λ → ℂ`;
- `χ`, `μ₁` and `fInf` as above, with `HasStableOrbitalValues D C ρ μ₁ f_∞`, and a natural
  number `N > 0` such that for every `P : RealRepresentation D C` with central character `χ⁻¹`,
  `tr P(f_∞) = eulerPoincare D C ρ P / N` (`P.HasTrace μ₁ f_∞`);
- a measure `μ_H` with `IsProductHaar μ₁ K_U μ_H` and any `Γ : GeometricSide μ_H f_∞ φ` for
  `φ = finiteTest(ι, s, c, f)`.

Then

`ι(∑_{i ≤ 2(n−1)} (−1)^i tr(h_λ ∘ f | N^i_λ)) = N · |ker¹(ℚ, G)| · Γ.value`,

with the trace `localTrace(i, s, c, hsplit, f)`.

Origin (Kottwitz 1992, printed pp. 655, 659–663). The test function `f_∞ ⊗ φ` transforms under
`A_G(ℝ)⁰`, the positive real scalars, by `χ`. The trace formula (4.1) writes the geometric side
as `∑_π m(π) tr π(f_∞ ⊗ φ)` over the automorphic representations `π` of `G(𝔸)` whose central
character is `χ⁻¹` on `A_G(ℝ)⁰` (equivalently, over the representations in the space of
functions on `G(ℚ) \ G(𝔸)` transforming under `A_G(ℝ)⁰` by `χ⁻¹`). For `π_∞` with central
character `χ⁻¹` on all of `Z(ℝ)`, `tr π_∞(f_∞) = ep(π_∞ ⊗ ξ) / N` (Lemma 3.2 with `N = N_∞`).

The `π` whose archimedean central character differs from `χ⁻¹` on `Z(ℝ)` contribute nothing in
total. Let `Z₁` be the compact part of `Z(ℝ)`, so `Z(ℝ) = A_G(ℝ)⁰ × Z₁`, and let
`f'_∞(g) = ∫_{Z₁} χ(z)⁻¹ f_∞(zg) dz` with `dz` the Haar probability measure on `Z₁`. By the
values of Lemma 3.1, `f'_∞` has the same stable orbital integrals as `f_∞`; Lemma 4.1 writes the
geometric side as `τ(G) ∑_{γ₀} SO_{γ₀}(f_∞ ⊗ φ)`, so it is the same for `f_∞` and `f'_∞`, and
by (4.1) so is the total spectral sum. On the spectral side, `tr π_∞(f'_∞) = tr π_∞(f_∞)` when
the central character of `π_∞` is `χ⁻¹` on `Z(ℝ)`, and `tr π_∞(f'_∞) = 0` for every other `π_∞`
in the sum: each such trace vanishes for the projected function. Comparing the two spectral
sums, the contributions of the `π` with another central character on `Z(ℝ)` vanish for `f_∞` in
aggregate, although not necessarily one by one. This is why the
proposition assumes `HasStableOrbitalValues` besides the traces: the traces are only prescribed
on representations with central character `χ⁻¹`.

On the cohomological side, Matsushima's formula on one copy `S_K` of the canonical model
(Kottwitz 1992, printed p. 655) gives the multiplicity of `π_f` as `m(π)` copies of
`H^*(𝔤, K_∞; π_∞ ⊗ ξ)`, which vanishes unless `π_∞` has central character `χ⁻¹` on `Z(ℝ)`. The
moduli scheme of the Harris tower is the disjoint union of `|ker¹(ℚ, G)|` such copies
(Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, III.1, printed
p. 92), and its cohomology carries the multiplicity `|ker¹(ℚ, G)|` (III.2, printed p. 103). So
the left side is `|ker¹(ℚ, G)| ∑_π m(π) ep(π_∞ ⊗ ξ) tr π_f(φ)`, which is `N · |ker¹(ℚ, G)|` times
the geometric side.

## Sources

R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), 653–665, registered as `kottwitz-1992-lambda-adic-simple-shimura`
(PDF page = printed page − 652): §3, printed p. 659 (Lemmas 3.1 and 3.2, `N_∞`); §4, printed
p. 660 (the trace formula (4.1) and Lemma 4.1); §5, printed pp. 661–663 (the Lefschetz number,
(5.1)–(5.3)); printed p. 655 (Matsushima's formula for one copy `S_K` of the canonical model).

R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
(1992), 373–444, registered as `kottwitz-1992-points-shimura-finite-fields`: §8, printed p. 400
(the moduli scheme is the disjoint union of `|ker¹(ℚ, G)|` copies of the canonical model) and
§19, printed p. 442 ((19.5) on the moduli scheme and (19.6) on one copy).

M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann.
of Math. Stud. 151 (2001), registered as `harris-taylor-2001-geometry-cohomology-simple-shimura`:
III.1, printed p. 92 (the complex points of the Harris moduli scheme are `|ker¹(ℚ, G)|` copies)
and III.2, printed p. 103 (Matsushima's formula with multiplicity `|ker¹(ℚ, G)|`).

The two propositions transcribe the two halves of Kottwitz's comparison onto the Library's
objects: the comparison is split at the geometric side of (4.1), which is the common term.
