# Kottwitz's (5.1)–(5.5) on a family of charts, with the stable orbital matching as a hypothesis

> **Historical CM chart.** The comparison in `CMHarrisKottwitzHeckeTraceOnStatement`, `CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement` uses the original index. At `vθ` on the normalized tower use `θ.comp (starRingEnd ℂ)` for the spherical test. Carry this index through the polynomial comparison as well. For a restricted family check which charts it admits. The conditional reductions retain their stated hypotheses. See [CM place and frame conventions](../../../../notes/harris/cm-frame-frobenius-conventions.md).

Module `Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMatchedHeckeTrace`, namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`. In R. E. Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*, Invent. Math. 108 (1992), §5,
printed pp. 661–663, Kottwitz passes from the point count (5.1) to the global stable sum (5.2)
by Lemma 3.1 and a signed local identity between his test function `φ_j` and its base-change
image `f_j`: at every semisimple `γ_p ∈ G(ℚ_{p₀})`, the stable orbital integral of `f_j` equals
the sum of the signed twisted orbital integrals of `φ_j` over the twisted conjugacy classes in
the norm fibre of `γ_p` (the fundamental lemma for `φ_j` and `f_j`, foot of p. 662). This
module carries that local identity as a hypothesis, on a family of unramified charts. It uses
the definitions
`KottwitzLocal.ChartStableOrbitalMatching`, `KottwitzLocal.ChartFamily`,
`KottwitzLocal.ChartFamily.all`, `KottwitzLocal.ChartFamily.IsInfinite` and
`KottwitzLocal.StableOrbitalMatchingOn` of the module
`Langlands.Shimura.Unitary.KottwitzChartStableMatching`. It contains:

- `CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement`, a proposition: the passage from (5.1)
  through (5.2) to (5.3), with the local identity behind (5.2) supplied;
- `cmHarrisKottwitzMatchedHeckeFrobeniusTrace_of_frobeniusTrace`, a theorem: the identity
  `CMHarrisKottwitzHeckeFrobeniusTraceStatement` for every spherical base change implies the
  matched one;
- `CMHarrisKottwitzHeckeTraceOnStatement 𝒢`, a proposition: the statement
  `CMHarrisKottwitzHeckeTraceStatement` with its chart clause restricted to the charts of a
  family `𝒢`;
- `cmHarrisKottwitzHeckeTraceOn_all_iff`, a theorem: for the family of all charts the statement
  on `𝒢` is equivalent to `CMHarrisKottwitzHeckeTraceStatement`;
- `cmHarrisKottwitzHeckeTraceOn_of_inputs`, a theorem: the statement on `𝒢` follows from named
  inputs, the matching on `𝒢` and `𝒢.IsInfinite`;
- `cmHarrisKottwitzHeckeTrace_of_matchedInputs`, a theorem: the same inputs and the matching at
  every chart give `CMHarrisKottwitzHeckeTraceStatement`.

The four theorems are proved and use only the standard axioms. The two propositions are stated
and not proved here.

The parameter telescope (the data `D`, `C`, the premises from `preservation` to `htor`, the
representability `q`, the coefficient field `K`, `ρ`, `existence`, `geometry`, `hRigid`, the
small level `U`), the universes `wS`, `wR` and the local notations `derivedInstances(ℓ)`, `vθ`,
`frobAt`, `heckeGaloisTrace`, `heckeTraceAt` and `localTrace` are those of
`HarrisTaylorCMKottwitzHeckeTraceReduction`, verbatim. `F` is the CM field, and `L ⊆ F` is the
imaginary quadratic field with `τ₀ : L → ℂ`. `Φ = harrisCMSection E (algebraMap L F) τ₀` and
`hΦ` is its CM-section proof. `N^i_λ` is the space of `K_U`-fixed vectors of
`H^i(S, W)_λ ⊗_{K_λ} K_λ`, and `localTrace(i, s, c, hsplit, f)` is `tr(h_λ ∘ f | N^i_λ)`
(`cmHarrisTowerFixedHeckeLocalTrace`).

## `CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement`

This is the statement `CMHarrisKottwitzHeckeFrobeniusTraceStatement` (module
`HarrisTaylorCMKottwitzHeckeTraceReduction`) with one more hypothesis,
`KottwitzLocal.StableOrbitalMatchingIdentity B`, inserted after the binder of its spherical base
change `B`. Nothing else is changed. In full: assume every nonzero element of `A` is a unit,
`3 ≤ n` or there is a real place other than the distinguished one, and `ρ` is irreducible over
`K̄`. Then for every `h = ∑_{g ∈ s} c(g) [K_U g K_U]` there is a finite set `S` of primes with
the following property. Take

- a prime `p₀ ∉ S` unramified in `F`;
- a chart `c'` and a subgroup `K^{p₀}` with `hsplit : K_U = c'.level × K^{p₀}`;
- `θ : ℂ → ℚ̄_{p₀}` and `j > 0`;
- a test datum `T : TestDatum c' θ C.hodgeFunction j` and a spherical base change `B` for `T`
  with `StableOrbitalMatchingIdentity B`;
- a coefficient place `λ` above `ℓ ≠ p₀`.

Then

`n · ∑_{i ≤ 2(n−1)} (−1)^i tr(h_λ ∘ Φ_v^j | N^i_λ) = ∑_{i ≤ 2(n−1)} (−1)^i tr(h_λ ∘ f_j | N^i_λ)`

with `Φ_v` the chosen geometric Frobenius at `v = vθ` and `f_j = B.fj`.

Origin. The alternating sum on the left, before multiplication by `n`, is the Lefschetz number
of `h` twisted by `Φ_v^j` (printed p. 661). Here `p₀` is a prime of good reduction at which
`h = h^{p₀} ⊗ 1_{L_p}`. Kottwitz's point count (5.1) writes the Lefschetz number as a sum over
representatives `γ₀` of the stable conjugacy classes in `G(ℚ)` and over pairs `(γ, δ)`, with
`γ ∈ G(𝔸_f^{p₀})` and `δ ∈ G(E_j)`, where `E_j` is the unramified extension of degree `j` of
the completion `E_v` of the reflex field, of signs, volumes and `O_γ(h^{p₀}) TO_δ(φ_j)`.

The hypothesis `StableOrbitalMatchingIdentity B` is the signed local identity at the foot of
p. 662 and the head of p. 663: for every semisimple `γ_p ∈ G(ℚ_{p₀})`,

`SO_{γ_p}(f_j) = ∑_δ e(δ) TO_δ(φ_j)`,

where `δ` runs over the twisted conjugacy classes in `G(E_j)` whose norm is conjugate to `γ_p`.
Lemma 3.1 and this identity give the global stable sum (5.2),
`τ(G) ∑_{γ₀} SO_{γ₀}(h^{p₀} f_j f_∞)`, over representatives `γ₀` of the rational stable
conjugacy classes. Lemma 4.1 and the trace formula (4.1) give (5.3),
`∑_π m(π) tr π(h^{p₀} f_j f_∞)`. Lemma 3.2 and Matsushima's formula then give the right side,
with Kottwitz's archimedean factor `N_∞ = n` for the Harris signatures. The derivation of this
factor is in `HarrisTaylorCMKottwitzHeckeTraceReduction.md`. With the local identity supplied,
the statement uses no fundamental lemma.

## `cmHarrisKottwitzMatchedHeckeFrobeniusTrace_of_frobeniusTrace`

`CMHarrisKottwitzHeckeFrobeniusTraceStatement` implies
`CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement`, with the same finite set `S` for each
`h`. The first asserts the identity for every spherical base change `B`; the second asserts it
only for those `B` with `StableOrbitalMatchingIdentity B`. The proof discards the matching
hypothesis. So the inputs of `cmHarrisKottwitzHeckeTrace_of_inputs` give the inputs of the
reductions below, apart from the matching, which those reductions take as a separate hypothesis.

## `CMHarrisKottwitzHeckeTraceOnStatement`

For a family `𝒢 : KottwitzLocal.ChartFamily D.toSecondKindInvolution n`, that is, a predicate
`𝒢 p₀ c'` on the unramified charts `c'` of rank `n` at every prime `p₀`,
`CMHarrisKottwitzHeckeTraceOnStatement 𝒢` is `CMHarrisKottwitzHeckeTraceStatement` (module
`HarrisTaylorCMKottwitzHeckeTraceInputs`), verbatim, with the hypothesis `𝒢 p₀ c' →` inserted
after the binder `∀ c'` of the chart clause. In full: under the hypotheses on `A`, `n` and `ρ`
above, for every admissible `π_f` that is absolutely irreducible with `π_f^{K_U} ≠ 0`, and every
isolating Hecke datum `(s, c, S₁)` for `π_f` (`IsCMHarrisKottwitzIsolatingHeckeDatum`), there
are an integer `a` and a finite set `S` of primes such that

- (auxiliary clause, unchanged) for every coefficient place `λ` above `ℓ` and every finite set
  `T` of finite places of `ℚ`, there are a place `p ∉ T` with `p ≠ ℓ`, a place `v` of `F` above
  `p` and a monic `P ∈ K[X]` of positive degree with `P(0) ≠ 0` such that
  `CMHarrisKottwitzHeckeTraceAt` holds at `v` with `a` and `P`;
- (chart clause) for every prime `p₀ ∉ S` unramified in `F`, every unramified chart `c'` at
  `p₀` with `𝒢 p₀ c'` whose level `L_p` gives `K_U = L_p × K^{p₀}` for some `K^{p₀}`, every
  factorization `π_f ≅ π_{p₀} ⊗ π^{p₀}`, every `θ : ℂ → ℚ̄_{p₀}`, every square root `sq` of
  `p₀`, every right-frame Kottwitz polynomial `P` of `π_{p₀}` (`IsKottwitzFramePolynomial`) and
  every coefficient place above `ℓ ≠ p₀`, `CMHarrisKottwitzHeckeTraceAt` holds at `vθ` with `a`
  and `P`.

The chart clause covers only the charts of `𝒢`. The auxiliary clause is unchanged; the
reduction below takes its prime from `𝒢`.

## `cmHarrisKottwitzHeckeTraceOn_all_iff`

For `𝒢 = KottwitzLocal.ChartFamily.all D.toSecondKindInvolution n`, the constantly `True`
family, `CMHarrisKottwitzHeckeTraceOnStatement 𝒢` is equivalent to
`CMHarrisKottwitzHeckeTraceStatement`, with the same `a` and `S` in both directions. The
inserted hypothesis is `True`: one direction supplies `trivial`, the other discards it.

## The reduction

`cmHarrisKottwitzHeckeTraceOn_of_inputs` takes a family `𝒢` and proves
`CMHarrisKottwitzHeckeTraceOnStatement.{wS, wR} … 𝒢` from:

- `hmodel : CMHarrisTowerSemisimpleHeckeModelStatement.{wS, wR} …`;
- `hfrob : CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement.{wS, wR} …`;
- `hspec : CMHarrisKottwitzSpectralIsolationStatement.{wS, wR} …`;
- `htest : KottwitzLocal.SphericalBaseChangeExistenceStatement.{0, 0, 0, 0}
  D.toSecondKindInvolution n hΦ`;
- `hsti`: `KottwitzLocal.SphericalTraceIdentity hΦ B
  (harrisCharts_hodgeFunction_add_conjugate hΦ C)` for every spherical base change `B` of every
  test datum with signature `C.hodgeFunction`;
- `hframe : KottwitzLocal.FramePolynomialExistenceStatement.{0, 0, 0, 0, 0}
  D.toSecondKindInvolution n hΦ`;
- `hmatch : KottwitzLocal.StableOrbitalMatchingOn.{0, 0, 0, 0} hΦ C.hodgeFunction 𝒢`: for every
  prime `p₀`, every chart `c'` with `𝒢 p₀ c'`, every `θ`, every `j > 0`, every test datum `T`
  and every spherical base change `B` for `T`, `StableOrbitalMatchingIdentity B`;
- `hinf : 𝒢.IsInfinite`: for every finite set `X` of natural numbers there is a prime `p₀ ∉ X`
  with `𝒢 p₀ c'` for every unramified chart `c'` at `p₀`.

The first six inputs are those of `cmHarrisKottwitzHeckeTrace_of_inputs` (module
`HarrisTaylorCMKottwitzHeckeTraceReduction`), with `hfrob` replaced by its matched form. The
proof follows that of `cmHarrisKottwitzHeckeTrace_of_inputs`.

1. Finiteness of `N^i_λ`, from `hmodel` and `heckeModelExtendScalars`.
2. `hfrob` gives `S_f`; `hspec` gives `a` and `S_b`; `0 < n` follows from
   `CentralSimpleUnitaryData.rank_gt_one`. The set of the conclusion is `S = S_f ∪ S_b`. It does
   not depend on `λ`, `ℓ`, the chart, `θ` or `P`.
3. Chart places. Let `p₀ ∉ S_f ∪ S_b` satisfy the chart hypotheses with a chart `c'` and `θ`,
   let the matching `ChartStableOrbitalMatching hΦ C.hodgeFunction c' θ` hold, and let `P` be a
   frame polynomial of `π_{p₀}` for a square root `sq`. `π_{p₀}` is admissible
   (`isAdmissible_localComponent`). Take `j₀ : K_λ → ℂ`, the coefficient completion embedding
   followed by `padicAlgClComplexEquiv`, and `N = 1`. For `k ≥ 1`, `htest` gives a test datum
   `T` and a base change `B` of degree `k`. The matching gives
   `StableOrbitalMatchingIdentity B`. Then `hfrob` with it, together with `hspec` for
   `f = B.fj`, give `n · ∑ (−1)^i tr(h_λ ∘ Φ_v^k) = n · a · tr(f_k | π_{p₀}^{L_p})`. Cancel `n`
   in `K_λ`, which has characteristic zero. The complex clause of `hsti` gives
   `tr(f_k | π_{p₀}^{L_p}) = ∑ z^k` over the roots of `P`, and applying `j₀` gives
   `CMHarrisKottwitzHeckeTraceAt` at `vθ`.
4. The chart clause. For a chart `c'` with `𝒢 p₀ c'`, `hmatch p₀ c'` supplies the matching at
   `(c', θ)`, and step 3 applies.
5. The auxiliary clause. Let `S₂` be the finite set of
   `KottwitzUnramified.exists_goodPrimes_factorization` for `K_U` and `π_f`, and let
   `X = S_f ∪ S_b ∪ S₂ ∪ {primes of the places in T ∪ {ℓ}}`. `hinf X` gives a prime `p₀ ∉ X`
   such that `𝒢` contains every unramified chart at `p₀`. Since `p₀ ∉ S₂`, `F` is unramified at
   `p₀`, and there are a chart `c'` with `K_U = c'.level × K^{p₀}` and a factorization
   `π_f ≅ π_{p₀} ⊗ π^{p₀}`. The chart `c'` lies in `𝒢`, so with
   `θ = padicAlgClComplexEquiv⁻¹`, `hmatch` gives the matching at `(c', θ)`. A square root of
   `p₀` in `K̄`, `isSphericalIrreducible_of_fixedVectors_ne_bot` and `hframe` give a frame
   polynomial `P` over `K`. It is monic, of positive degree `∏_τ binom(n, h_τ)`, with
   `P(0) ≠ 0`. Step 3 at `p₀` gives the identity at `v = harrisPlace p₀ θ (Φ C.distinguished)`.
   The place `rationalPrimePlace p₀` lies outside `T` and differs from `ℓ`.

The hypothesis `𝒢.IsInfinite` is used only in step 5.

## The published target from the matching at every chart

`cmHarrisKottwitzHeckeTrace_of_matchedInputs` takes the first six inputs above and
`hmatch : KottwitzLocal.StableOrbitalMatchingOn.{0, 0, 0, 0} hΦ C.hodgeFunction
(KottwitzLocal.ChartFamily.all D.toSecondKindInvolution n)`, the matching at every unramified
chart. It proves `CMHarrisKottwitzHeckeTraceStatement.{wS, wR} …`: the family of all charts is
infinite (`KottwitzLocal.ChartFamily.isInfinite_all`), so `cmHarrisKottwitzHeckeTraceOn_of_inputs`
gives the statement on that family, and `cmHarrisKottwitzHeckeTraceOn_all_iff` turns it into
the published statement.

## Sources

R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), 653–665, registered
`kottwitz-1992-lambda-adic-simple-shimura` (PDF page = printed page − 652): §5, printed
pp. 661–663. The relevant parts are the Lefschetz number, the point count (5.1), the signed
local identity for `φ_j` and `f_j` at every semisimple element (foot of p. 662, head of
p. 663), the global stable sum (5.2) that Lemma 3.1 and this identity give, and (5.3) through
(5.5). §3, printed p. 659 has Lemma 3.1, Lemma 3.2 and `N_∞`.

The proposition `CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement` transcribes the passage
from (5.1) through (5.2) to (5.3) onto the Library's objects, with the local identity behind
(5.2) as a hypothesis. The implication from the unmatched identity, the restriction of the
chart clause to a family of charts, the equivalence for all charts, the reduction and the
corollary are internal derivations. They add no mathematical claim beyond the inputs they
name.
