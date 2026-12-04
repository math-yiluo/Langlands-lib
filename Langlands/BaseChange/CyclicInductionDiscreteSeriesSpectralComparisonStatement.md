# The Galois-averaged trace identity at a globalizing place (statement)

Module `Langlands.BaseChange.CyclicInductionDiscreteSeriesSpectralComparisonStatement`,
namespace `Langlands.BaseChange`. It contains one proposition definition and no proof:

- `Langlands.BaseChange.CyclicInductionDiscreteSeriesSpectralComparisonStatement.{u, v, uV, uW}`.

The universes are those of `CyclicInductionDiscreteSeriesGlobalComparisonStatement`: `u` for
`F`, `v` for `E`, `uV` for the space of `π` and `uW` for the space of `τ`.

## Statement

The hypotheses are exactly those of `CyclicInductionDiscreteSeriesGlobalComparisonStatement`
(module `Langlands.BaseChange.CyclicInductionDiscreteSeriesGlobalComparisonStatement`; its
Markdown lists them): a cyclic extension `E/F` of nonarchimedean local fields of degree `d`
with generator `σ₀`, `F` of characteristic zero, `m > 0`; a cyclic extension `L/K` of number
fields of degree `d` with generator `σK`, split with the cyclic shift at every infinite place of
`K`; a finite place `v₀` of `K` with homeomorphic ring isomorphisms `φ : K_{v₀} ≃ F` and
`ψ : K_{v₀} ⊗_K L ≃ E` compatible with the algebra maps and carrying `id ⊗ σK` to `σ₀`; inert
places of `K` of arbitrarily large norm outside every finite set; the transfer data `κ` (a
continuous character of `Fˣ` with kernel `LocalClassField.normSubgroup F E`), `b` and
`e₀ ≠ 0` with `σ₀ e₀ = (−1)^{m(d−1)} e₀`; and an irreducible representation `τ` of `GL_m(E)` on
`W : Type uW` with `JacquetLanglands.IsSquareIntegrable τ`.

With the Borel σ-algebras on `GL_{md}(F)` and `GL_m(E)`, the statement asserts that there are
Haar measures `μG` on `GL_{md}(F)` and `μH` on `GL_m(E)` and admissibility witnesses `hτσ j`
for the conjugates `τ ∘ GL_m(σ₀^j)`, `j : Fin d` (`τ.comp (Matrix.GeneralLinearGroup.map
(σ₀ ^ j))`, `σ₀^j` applied to the matrix entries), such that, writing

`Σ(f) = ∑ j : Fin d, Character.distribution μH (τ ∘ GL_m(σ₀^j)) (hτσ j) f`,

one of the following holds.

1. There are `V : Type uV`, a representation `π` of `GL_{md}(F)` on `V`, a proof `hπ` of its
   admissibility, `A : Module.End ℂ V` and `c : ℂ` such that `π` is irreducible, unitarizable
   and generic (in the form of `CyclicInductionDiscreteSeriesGlobalComparisonStatement`),
   `IsKappaIntertwiner κ π A` (so `A ≠ 0`), and
   `Σ(f) = c * twistedDistribution μG π hπ A φ'`
   for every Schwartz–Bruhat `φ'` on `GL_{md}(F)` with `IsRegularSupported φ'` and every
   Schwartz–Bruhat `f` on `GL_m(E)` supported in the elements `h` with
   `restrictionEmbedding b m h` regular semisimple, such that
   `AreKappaMatching b κ σ₀ e₀ μG μH φ' f`.
2. `Σ(f) = 0` for all such pairs `(φ', f)`.

The measures are fixed by the statement, not quantified universally.

## Relation to the global comparison statement

The proposition differs from `CyclicInductionDiscreteSeriesGlobalComparisonStatement` in three
ways: the trace of `τ` is replaced by the sum of the traces of its `d` Galois conjugates, the
second alternative allows the case that no cuspidal representation over `K` occurs, and the
Haar measures are those of some pair rather than of every pair. Each difference is removed by a
local argument:

- the invariance of traces under Galois conjugation on matching tests gives
  `Σ(f) = d · tr τ(f)` for every regularly supported `f` that matches some function: by
  Henniart–Herb §4.4, Remark 2, such an `f` has `Gal(E/F)`-invariant orbital integrals, so
  `τ` and `τ ∘ GL_m(σ₀^j)` have the same trace at `f` (this local fact is not proved in this
  module);
- in the second alternative, `CyclicInductionDiscreteSeriesTraceNonvanishingStatement` gives a
  regularly supported `κ`-transfer-compatible `f` with `tr τ(f) ≠ 0`, and the second part of
  `CyclicInductionRegularTransferStatement` gives a regularly supported `φ'` matching it, a
  contradiction since `d > 0`;
- rescaling `μG` and `μH` rescales both sides compatibly, as explained in the Remarks of the
  Markdown of `CyclicInductionDiscreteSeriesGlobalComparisonStatement`.

So the first alternative with the constant `c / d` gives the conclusion of
`CyclicInductionDiscreteSeriesGlobalComparisonStatement`. Conversely, that conclusion and the
same Galois invariance give the first alternative here with `d · c`, for every pair of Haar
measures.

## Source

Henniart–Herb 1995, §§8.2–8.11 and Lemma 8.13 (printed pp. 173–179). The proposition is an
adaptation of their argument, not a statement printed there. In §8.10 (printed p. 177) the
comparison gives, for a cuspidal representation `Π` of `GL_{md}` over `K`, an identity
`d · ∏_{v ∈ S} tr(Π_v(φ_v) A_v) = ∑_ρ ∏_{v ∈ S} tr ρ_v(f_v)`, the sum running over the distinct
cuspidal representations `ρ` of `GL_m` over `L` whose unramified Hecke functionals outside `S`
correspond to those of `Π` under the homomorphisms of unramified Hecke algebras. By §8.7 `Π`
can be chosen so that these are the functionals of the cuspidal representation `T` of `GL_m`
over `L` with `T_{v₀} ≅ τ`, and Lemma 8.11 identifies the `ρ` with the conjugates of `T` under
`Gal(L/K)`. At the top of printed p. 178 Henniart–Herb note that
`tr T_v^g(b_v φ_v) = tr T_v(b_v φ_v)` for `g` in the Galois group, where for `v` outside `S` the
function `b_v φ_v` is the spherical transfer of §8.8, and deduce from (8.10) the equality
`∏_{v ∈ S} tr(Π_v(φ_v) A_v) = ∏_{v ∈ S} tr T_v(f_v)` of single products over `S`. This uses
that the products `∏_{v ∈ S} tr T_v^g(f_v)` for the conjugates are all equal, which at `v₀` is
the invariance of traces under Galois conjugation for the matching test `f_{v₀}` (§4.4,
Remark 2). Since `tr T_v(f_v) ≠ 0` at the places `v ≠ v₀` of `S` (§8.7), the end of §8.11 gives
a constant `c` with `tr τ(f_{v₀}) = c · tr(π_{v₀}(φ_{v₀}) A_{v₀})` whenever `φ_{v₀}` and
`f_{v₀}` have matching orbital integrals. In §§8.8–8.11 the tests at `v₀` transform under the
centre by a fixed character; §8.12 passes from compactly supported matching tests to tests of
that kind by integration over the centre. The proposition keeps the sum over the conjugates at
`v₀`, written as the sum over all `j : Fin d` (which counts each distinct conjugate equally
often), uses compactly supported tests, leaves the collapse of the sum to the separate local
invariance of traces, and allows the case in which no `Π` occurs. The section "The argument in the source" of the
Markdown of `CyclicInductionDiscreteSeriesGlobalComparisonStatement` describes the choice of
characters, local tests, the geometric side and the cusp over `L`.

## Remarks on the proof

The global argument runs as follows.

- **Tests.** Following §§8.3–8.6, the tests away from `v₀` are a matching pair from
  Theorem 7.9 at an inert unramified place `v₁` (supported on elliptic regular elements and
  built from matrix coefficients of supercuspidal representations, which is enough for both
  simple trace formulas), a test at an inert unramified place `v₂` supported near a strongly
  regular elliptic element, tests near a global regular element at the other finite places
  of the bad set, constant terms at the infinite places (which split in `L`), and spherical
  tests outside the bad set. The tests away from `v₀` on the side of `L` may be averaged over
  `Gal(L/K)`; matching is preserved (§4.4, Remark 2), and then conjugate cuspidal
  representations have equal traces against them.
- **Cusp over `L`.** At `v₀` a pseudo-coefficient of `τ` gives a nonzero geometric side
  (§8.7, with the element at `v₀` chosen so that the orbital integral of the Galois-averaged
  pseudo-coefficient is nonzero), hence a cuspidal representation `T` of `GL_m` over `L` with
  `T_{v₀} ≅ τ`.
- **Comparison.** The simple trace formula for `GL_m` over `L` and the `κ`-weighted simple
  trace formula for `GL_{md}` over `K` (Theorem 7.7), with a global character `η` of `K` whose
  kernel is the norm group of `L` and whose component at `v₀` is `κ` (§8.2), are compared
  for matching global tests; spherical variation outside the bad set and linear independence
  of characters of the unramified Hecke algebras isolate the Hecke eigensystem of `T`
  (§§8.8–8.10).
- **Fibre.** The cuspidal representations of `GL_m` over `L` with the same induced unramified
  data as `T` should be shown to be the Galois conjugates of `T`. Henniart–Herb's Lemma 8.11
  (proved in §8.13) gives this for the representations attached to a given cuspidal `Π` over
  `K`, and its printed proof uses the pole at `s = 1` of the partial Rankin–Selberg
  `L`-function of `Π × Π̃`. In the present proposition no `Π` is given, so a proof needs the
  fibre property without `Π`, by an argument different from the printed one (for instance
  through strong multiplicity one for isobaric representations). The components of the
  conjugates at the unique place above `v₀` are the conjugates `τ ∘ GL_m(σ₀^j)`, so the side
  of `L` is a nonzero multiple of `Σ(f)`.
- **Side of `K`.** By strong multiplicity one at most one cuspidal representation `Π` of
  `GL_{md}` over `K` has the induced Hecke eigensystem. If none occurs the side of `K` is zero
  and the second alternative holds. Otherwise `π` is `Π_{v₀}` transported along `φ`, and `A` is
  induced by multiplication by `η ∘ det`; unitarizability and genericity come from `Π` being
  cuspidal with unitary central character (the Library theorems
  `cuspidalUnitaryLocalUnitarity` and `cuspidalUnitaryLocalGenericity`).

At finite places of the bad set where `L` does not remain a field, `GL_m(L ⊗_K K_v)` is a
product, and the matching of tests there is not covered by `AreKappaMatching`, which needs a
field `E`; a proof has to supply that notion or avoid such places.

Sources: G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, §4.4 Remark 2 (printed p. 149), §§7.2–7.9, and
§§8.2–8.13 (printed pp. 173–179).
