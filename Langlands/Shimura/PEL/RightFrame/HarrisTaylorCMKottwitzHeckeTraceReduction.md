# Kottwitz's (5.1)–(5.5) for the Hecke-projected cohomology from local and global inputs

> **Historical CM chart.** The comparison in `CMHarrisKottwitzHeckeFrobeniusTraceStatement` uses the original index. At `vθ` on the normalized tower use `θ.comp (starRingEnd ℂ)` for the spherical test. The spectral isolation statement and the local admissibility lemmas are separate. The conditional reductions retain their stated hypotheses. See [CM place and frame conventions](../../../../notes/harris/cm-frame-frobenius-conventions.md).

This module reduces `RightFrame.CMHarrisKottwitzHeckeTraceStatement` (module
`RightFrame/HarrisTaylorCMKottwitzHeckeTraceInputs`) to two global propositions stated here,
the semisimple Hecke model of the tower, and three local propositions about Kottwitz's test
functions. It contains two groups of declarations.

- In `Langlands.Shimura.KottwitzUnramified`: the action of the local spherical Hecke algebra
  at a prime `p₀` on vectors fixed by a level `J = L_p × K^{p₀}`, and the admissibility of
  the local component of a factorizable admissible representation. These are proved.
- In `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`: the trace
  `cmHarrisTowerFixedHeckeLocalTrace`, the propositions
  `CMHarrisKottwitzHeckeFrobeniusTraceStatement` and
  `CMHarrisKottwitzSpectralIsolationStatement`, and the proved reduction
  `cmHarrisKottwitzHeckeTrace_of_inputs`.

The parameter telescope of the second group (the data `D`, `C`, the geometric premises from
`preservation` to `htor`, the representability `q`, the coefficient field `K`, the
representation `ρ`, `existence`, `geometry`, `hRigid` and the small level `U`) and the
universes `wS`, `wR` are those of `RightFrame/HarrisTaylorCMKottwitzHeckeTraceInputs`,
verbatim, and so are the local notations `derivedInstances(ℓ)`, `vθ`, `heckeGaloisTrace` and
`heckeTraceAt`.

## The local Hecke algebra on vectors fixed by a split level

Fix a prime `p₀`, a finite-dimensional `ℚ`-algebra `A` with involution `τ`, and write
`G(𝔸_f) ≃ G(ℚ_{p₀}) × G(𝔸_f^{p₀})` for the splitting `localSplit p₀ τ` (module
`Langlands.Shimura.Unitary.KottwitzGoodPrimesFactorization`).

- `localInclusion p₀ τ : G(ℚ_{p₀}) →* G(𝔸_f)` is `x ↦ (x, 1)` and
  `awayInclusion p₀ τ : G(𝔸_f^{p₀}) →* G(𝔸_f)` is `y ↦ (1, y)`. The lemmas
  `localInclusion_mul_awayInclusion`, `awayInclusion_mul_localInclusion` and
  `localInclusion_mul_awayInclusion_localSplit` say that the two images commute and that
  `g = (g_{p₀}, 1)(1, g^{p₀})`; `finiteLocalMap_awayInclusion` and
  `finiteAdelicPointsSplit_awayInclusion_snd` compute the components of `(1, y)`.
- Let `J ⊆ G(𝔸_f)` have image `L_p × K^{p₀}` under the splitting (hypothesis `hsplit`, in the
  form used by `RightFrame.CMHarrisKottwitzHeckeTraceStatement`). Then `localInclusion_mem`,
  `awayInclusion_mem`, `localSplit_fst_mem` and `localSplit_snd_mem` relate membership in `J`
  to membership of the components in `L_p` and `K^{p₀}`.
- For a representation `ρ` of `G(𝔸_f)` over a field `R` of characteristic zero,
  `fixedVectors_le_localInclusion` says that the `J`-fixed vectors are fixed by `L_p` acting
  through `localInclusion`. `splitLocalHeckeAction ρ hsplit f` is the endomorphism of the
  `J`-fixed vectors given by the spherical Hecke action
  `KottwitzLocal.sphericalHeckeAction (ρ.comp (localInclusion p₀ τ)) f` of a rational-valued
  `f ∈ H(G(ℚ_{p₀}), L_p)` (module `KottwitzSphericalTrace`). It lands in the `J`-fixed
  vectors: the operator is a sum of translates by elements of `G(ℚ_{p₀})`, which commute with
  `(1, y)` (`awayInclusion_sphericalHeckeAction`), and its values are `L_p`-fixed.
  `splitLocalHeckeAction_coe` is the defining equation.

This is the action of `f_p ∈ H(G(ℚ_p), K_p)` on `π_f^K = π^{p, K^p} ⊗ π_p^{K_p}` used by
Kottwitz (1992), §5, printed p. 663, for `K = K^p K_p`.

## Admissibility of the local component

Let `ρ_{p₀}` be a representation of `G(ℚ_{p₀})` on `V_p` and `ρ^{p₀}` one of `G(𝔸_f^{p₀})`
on `V_a`, over a field `k`, and let `G(𝔸_f)` act on `V_p ⊗ V_a` through the two projections.

- `fixedVectors_ne_bot_of_tprod_away`: if `J = L_p × K^{p₀}` fixes a nonzero vector of
  `V_p ⊗ V_a`, then `K^{p₀}` fixes a nonzero vector of `V_a`. Proof: choose a basis `b` of
  `V_p`; the coordinates `x ⊗ y ↦ b^*_i(x) y` commute with `1 ⊗ ρ^{p₀}(y)` and detect zero,
  so the coordinates of a nonzero `J`-fixed vector are `K^{p₀}`-fixed and one of them is
  nonzero.
- `isAdmissible_of_tprod`: if `ρ_{p₀} ⊗ ρ^{p₀}` is admissible and has a nonzero vector fixed
  by the open subgroup `J = L_p × K^{p₀}`, and `ρ_{p₀}` is smooth, then `ρ_{p₀}` is
  admissible. Proof: take a nonzero `K^{p₀}`-fixed `w` and a linear form `φ` with
  `φ(w) ≠ 0`. For an open subgroup `O` of `G(ℚ_{p₀})`, `v ↦ v ⊗ w` maps the `O`-fixed vectors
  of `ρ_{p₀}` injectively (`(1 ⊗ φ)(v ⊗ w) = φ(w) v`) into the vectors fixed by the open
  subgroup `J ∩ (O pulled back to G(𝔸_f))`, which form a finite-dimensional space.

`RightFrame.isAdmissible_localComponent` applies this to a factorization
`π_f ≅ π_{p₀} ⊗ π^{p₀}` of an admissible `π_f` with nonzero fixed vectors under the ordinary
level of `U`, through `Langlands.isAdmissible_of_equiv` and
`Langlands.fixedVectors_ne_bot_iff_of_equiv`.

## The trace of a Hecke element times a local spherical function

`cmHarrisTowerFixedHeckeLocalTrace … U ℓ lam i s c hsplit f` (notation
`localTrace(i, s, c, hsplit, f)`) is `tr(h_λ ∘ f | N^i_λ)`: the trace over `K_λ` of
`splitLocalHeckeAction` of `f ∈ H(G(ℚ_{p₀}), L_p)` on the vectors `N^i_λ` of
`H^i(S, W)_λ ⊗_{K_λ} K_λ` fixed by the ordinary level `K_U` of `U`, followed by the Hecke
element `h = ∑_{g ∈ s} c(g) [K_U g K_U]` over `K_λ`. It is defined for a prime `p₀` at which
`K_U = L_p × K^{p₀}` (`hsplit`). It is the analogue of `cmHarrisTowerFixedHeckeGaloisTrace`
(module `HarrisTaylorCMKottwitzIsolatingHeckeFunction`) with the Galois element replaced by a
local spherical function; like that trace it is `0` when `N^i_λ` is not finite free.

## The global propositions

Both propositions sum over the degrees `0 ≤ i ≤ 2(n − 1)`, as `CMHarrisKottwitzHeckeTraceAt`
does, and use unramified charts `c'` at `p₀` whose level `L_p = c'.level` gives
`K_U = L_p × K^{p₀}`. Both carry the factor `n`, which is Kottwitz's archimedean factor
`N_∞` for the Harris signatures; see "The factor `n`" below.

### `CMHarrisKottwitzHeckeFrobeniusTraceStatement`

Assume every nonzero element of `A` is a unit, `3 ≤ n` or there is a real place other than the
distinguished one, and `ρ` is irreducible over `K̄`. For every `h = ∑_{g ∈ s} c(g) [K_U g K_U]`
there is a finite set `S` of primes such that for every prime `p₀ ∉ S` unramified in `F`,
every chart `c'` and `K^{p₀}` with `hsplit`, every `θ : ℂ → ℚ̄_{p₀}`, every `j > 0`, every test
datum `T : KottwitzLocal.TestDatum c' θ C.hodgeFunction j` with spherical base change `B`,
and every coefficient place `λ` above `ℓ ≠ p₀`:

`n · ∑_i (−1)^i tr(h_λ ∘ Φ_v^j | N^i_λ) = ∑_i (−1)^i tr(h_λ ∘ f_j | N^i_λ)`,

with `Φ_v` the chosen geometric Frobenius at `v = vθ` and `f_j = B.fj`.

Origin. The sum on the left is the Lefschetz number of the Hecke correspondence `h` twisted
by `Φ_v^j` (Kottwitz 1992, §5, printed p. 661). For `p₀` outside a finite set depending on
`s`, every `g ∈ s` has `p₀`-component in `L_p` (finitely many adelic points have almost all
components integral), so `h = h^{p₀} ⊗ 1_{L_p}`. Kottwitz's (5.1) (the point count on the
good-reduction model at `v`), (5.2) (Lemma 3.1 and the fundamental lemma of Clozel and
Labesse for `φ_j` and `f_j`) and (5.3) (Lemma 4.1 and the trace formula (4.1)) give
`∑_π m(π) tr π(h^{p₀} f_j f_∞)` (printed pp. 661–663), where `f_∞` is the average over the
discrete-series packet `Π_∞` of the signed pseudo-coefficients (printed p. 659). By Lemma 3.2
(printed p. 659), `tr π_∞(f_∞) = N_∞⁻¹ ep(π_∞ ⊗ ξ)`, with `ep` the Euler–Poincaré
characteristic of `H^*(𝔤, K_∞; π_∞ ⊗ ξ)` and `N_∞ = |Π_∞| · |π_0(G(ℝ)/Z(ℝ))|`. Matsushima's
formula for the compact quotients (Borel–Wallach, VII.5.2; Kottwitz 1992, printed p. 655)
writes the cohomology as `⊕ m(π_f ⊗ π_∞) π_f ⊗ H^*(𝔤, K_∞; π_∞ ⊗ ξ)`, so the alternating
trace of `h ∘ f_j` is `∑_{π_f} (∑_{π_∞} m(π_f ⊗ π_∞) ep(π_∞ ⊗ ξ)) tr π_f(h^{p₀} f_j)`, which is
`N_∞` times the Lefschetz number; here `f_j` acts through `G(ℚ_{p₀}) → G(𝔸_f)`. On the full
moduli scheme both sides carry the factor `|ker¹(ℚ, G)|` described in
`HarrisTaylorCMKottwitzHeckeTraceInputs.md`, which does not change their ratio `N_∞ = n`.

### `CMHarrisKottwitzSpectralIsolationStatement`

Under the hypotheses of `RightFrame.CMHarrisKottwitzHeckeTraceStatement` (including an
isolating datum `IsCMHarrisKottwitzIsolatingHeckeDatum … U πf s c S₁`), there are an integer
`a` and a finite set `S` of primes such that for every prime `p₀ ∉ S` unramified in `F`, every
chart `c'` and `K^{p₀}` with `hsplit`, every factorization `π_f ≅ π_{p₀} ⊗ π^{p₀}`, every
rational-valued `f ∈ H(G(ℚ_{p₀}), L_p)` and every coefficient place `λ`:

`∑_i (−1)^i tr(h_λ ∘ f | N^i_λ) = n · a · tr(f | π_{p₀}^{L_p})`,

with `tr(f | π_{p₀}^{L_p}) = KottwitzLocal.sphericalHeckeTrace πp.representation f ∈ K`.

Origin. This is Kottwitz's passage from (5.3) to (5.5) (printed p. 663) on the cohomology
side. By Matsushima's formula, `N^i_λ` is the sum of the `π'^{K_U} ⊗ W^i(π')_λ`. Outside `S₁`
the function `h` is `h^{p₀} ⊗ 1_{L_p}`, and `f` is bi-invariant under `L_p`, so on
`π'^{K_U} = π'^{p₀, K^{p₀}} ⊗ π'^{L_p}_{p₀}` the operator `h ∘ f` is `h^{p₀} ⊗ f`. By the
isolation clause of the datum, `h` kills `π'^{K_U}` for `π' ≇ π_f`, hence so does `h ∘ f`. On
`π_f^{K_U}` the trace is `tr(h^{p₀} | π^{p₀, K^{p₀}}) tr(f | π_{p₀}^{L_p})`, and
`tr(h^{p₀} | π^{p₀, K^{p₀}}) = tr(h | π_f^{K_U}) = 1` because `π_{p₀}^{L_p}` is a line for
the hyperspecial `L_p` and the irreducible unramified `π_{p₀}`. Hence
`n · a = ∑_i (−1)^i dim W^i(π_f)_λ`. By Matsushima's formula on the full moduli scheme this
alternating sum is `|ker¹(ℚ, G)| · ∑_{π_∞} m(π_f ⊗ π_∞) ep(π_∞ ⊗ ξ)`, and by Lemma 4.2
(printed p. 660) the inner sum is `N_∞ · a(π_f)`, where `a(π_f)` is the integer defined on
printed p. 657 from the integral traces of the signed pseudo-coefficients. With `N_∞ = n`,
`a = |ker¹(ℚ, G)| · a(π_f)`, the coefficient of the full moduli scheme named in
`HarrisTaylorCMKottwitzHeckeTraceInputs.md`. It does not depend on `λ`.

### The factor `n`

Kottwitz's `N_∞` (printed p. 659) is `|Π_∞| · |π_0(G(ℝ)/Z(ℝ))|`. The discrete-series
`L`-packet `Π_∞` is indexed by the cosets of the real Weyl group in the complex Weyl group
(proof of Lemma 3.1, printed p. 659). Over `ℝ` the norm-one group is `∏_j U(n(i), n(i'))`
(printed p. 655); for the Harris signatures, `(n − 1, 1)` at the distinguished real place
and `(n, 0)` or `(0, n)` at the others, the index is `binom(n, 1) = n`, so `|Π_∞| = n`.
Every multiplier `ν` of `G(ℝ)` is positive when `3 ≤ n` or there is a second real place: at
a definite place `g^* g = ν` is positive definite, and at the distinguished place with
`n ≥ 3` a negative `ν` would exchange the signatures `(n − 1, 1)` and `(1, n − 1)`. Then
`G(ℝ)` is the product of the positive scalars and the connected norm-one group, so
`G(ℝ)/Z(ℝ)` is connected and `N_∞ = n`. The hypothesis `3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished`
is part of both propositions. As a check, Theorem 1 (printed p. 657) gives
`dim W(π_f) = a(π_f) · dim V(π_p, E_v)` for one canonical copy, and
`dim V(π_p, E_v) = binom(n, 1) = n` is the degree of the right-frame polynomial.

## The reduction

`cmHarrisKottwitzHeckeTrace_of_inputs` proves
`RightFrame.CMHarrisKottwitzHeckeTraceStatement.{wS, wR}` from:

- `hmodel : CMHarrisTowerSemisimpleHeckeModelStatement.{wS, wR} …` (module
  `HarrisTaylorCMKottwitzHeckeModel`);
- `hfrob : CMHarrisKottwitzHeckeFrobeniusTraceStatement.{wS, wR} …`;
- `hspec : CMHarrisKottwitzSpectralIsolationStatement.{wS, wR} …`;
- `htest : KottwitzLocal.SphericalBaseChangeExistenceStatement.{0, 0, 0, 0}
  D.toSecondKindInvolution n hΦ` (module
  `Langlands.Shimura.Unitary.KottwitzSphericalExistenceStatements`);
- `hsti`: `KottwitzLocal.SphericalTraceIdentity hΦ B
  (harrisCharts_hodgeFunction_add_conjugate hΦ C)` for every spherical base change `B` of every test datum with signature
  `C.hodgeFunction` (module `KottwitzSphericalTrace`);
- `hframe : KottwitzLocal.FramePolynomialExistenceStatement.{0, 0, 0, 0, 0}
  D.toSecondKindInvolution n hΦ`.

The Lean proof runs as follows, with `s`, `c`, `S₁` and the datum given.

1. Finiteness. For every `λ` and `i`, `hmodel` gives a `K`-model `B i` of finite dimension and
   an isomorphism `K_λ ⊗_K B i ≃ H^i(S, W)_λ^{K_U}`; `heckeModelExtendScalars` transports it
   to `N^i_λ`, which is therefore finite over `K_λ`.
2. Exceptional primes. `hfrob` applied to `(s, c)` gives `S_f`; `hspec` applied to the datum
   gives `a` and `S_b`. The integer of the conclusion is `a`, and its set is `S_f ∪ S_b`. The
   rank is positive: `0 < n` follows from `CentralSimpleUnitaryData.rank_gt_one`.
3. Chart places. Let `p₀ ∉ S_f ∪ S_b` satisfy the chart hypotheses, with `θ`, `sq` and a
   frame polynomial `P` of `π_{p₀}`. Then `π_{p₀}` is admissible
   (`isAdmissible_localComponent`). Take `j₀ : K_λ → ℂ` to be `padicAlgClComplexEquiv`
   composed with `coefficientCompletionEmbedding`, and `N = 1`. For `k ≥ 1`, `htest` (with
   `0 < n`) gives a test datum `T` and a base change `B` of degree `k`. Then `hfrob` and
   `hspec` (with `f = B.fj`) give
   `n · ∑ (−1)^i tr(h_λ ∘ Φ_v^k | N^i_λ) = n · a · tr(f_k | π_{p₀}^{L_p})` in `K_λ`. Since
   `K_λ` has characteristic zero, `n ≠ 0` there and `mul_left_cancel₀` gives
   `∑ (−1)^i tr(h_λ ∘ Φ_v^k | N^i_λ) = a · tr(f_k | π_{p₀}^{L_p})`. The complex
   clause of `hsti` with `ι = j₀ ∘ (K → K_λ)` gives
   `ι(tr(f_k | π_{p₀}^{L_p})) = ∑_{roots z of P} z^k`. Applying `j₀` gives
   `CMHarrisKottwitzHeckeTraceAt` at `vθ`.
4. Auxiliary places. `KottwitzUnramified.exists_goodPrimes_factorization` (with
   `kottwitzGoodPrimesCofinite` and `unramifiedChartHeckeCommutative`) gives a finite set
   `S₂` outside which `F` is unramified, there is a chart whose level gives
   `K_U = L_p × K^{p₀}`, and `π_f` factors as `π_{p₀} ⊗ π^{p₀}`. Choose a prime `p₀` larger
   than every element of `S_f ∪ S_b ∪ S₂` and of the primes of the places in `T ∪ {ℓ}`
   (`Nat.exists_infinite_primes`). Take `θ = padicAlgClComplexEquiv⁻¹` and a square root of
   `p₀` in `K̄` (`IsAlgClosed.exists_pow_nat_eq`). The component `π_{p₀}` is spherical and
   irreducible over `K̄` (`isSphericalIrreducible_of_fixedVectors_ne_bot`), so `hframe` (with
   `0 < n`) gives a frame polynomial `P` over `K`. It is monic with `P(0) ≠ 0`
   (`IsKottwitzFramePolynomial.monic_and_natDegree`,
   `IsKottwitzFramePolynomial.eval_zero_ne_zero`), and its degree `∏_τ binom(n, h_τ)` is
   positive since every Hodge number `h_τ` is at most `n` (`cmHodge_add`). Step 3 at `p₀`
   gives the identity at `v = harrisPlace p₀ θ (Φ C.distinguished)`.

## Sources

R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), 653–665, registered
`kottwitz-1992-lambda-adic-simple-shimura` (PDF page = printed page − 652): §1, printed
p. 655 (Matsushima's formula, the signatures `U(n(i), n(i'))`) and p. 657 (the packet `Π_∞`,
the integer `a(π_f)`, Theorem 1); §3, printed p. 659 (Lemma 3.1, the averaged function `f_∞`,
`N_∞` and Lemma 3.2); §4, printed p. 660 (Lemma 4.2); §5, printed pp. 661–663: the Lefschetz
number, (5.1)–(5.5), the function `f_j` with
`tr π_p(f_j) = tr(Φ_v^j; V(π_p, E_v))` (p. 662) and the factorization
`tr π_f(f^p f_j) = tr π^p(f^p) tr π_p(f_j)` for `K_p`-bi-invariant `f_j` (p. 663).

A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, 2nd ed., Mathematical Surveys and Monographs 67, American Mathematical
Society (2000), registered `borel-wallach-2000-continuous-cohomology-2nd-ed`: VII.5.1–5.2, printed
pp. 147–148 (Matsushima's formula for compact quotients).

The two global propositions transcribe these sources onto the Library's objects. The local
Hecke action, the admissibility lemmas and the reduction are internal derivations and add no
mathematical claim beyond them.
