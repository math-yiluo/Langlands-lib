# The trace identity of a discrete series at a globalizing place

`Langlands.BaseChange.CyclicInductionDiscreteSeriesGlobalComparisonStatement` states the
conclusion of Henniart–Herb, §§8.2–8.11 with Lemma 8.13: the local character identity of
Theorem 8.1 (A)(i) with a constant that is not yet known to be nonzero. The file states the
proposition and does not prove it.

## Statement

The universes are `u` for the base field `F`, `v` for the extension `E`, `uV` for the space
of the representation `π` of `GL_{md}(F)` and `uW` for the space of `τ`.

The local data are those of `CyclicInductionDiscreteSeriesLiftStatement`: a nonarchimedean
local field `F` of characteristic zero, a nonarchimedean local field `E` that is a
finite-dimensional `F`-algebra with its module topology, `σ₀ : E ≃ₐ[F] E` with
`IsCyclicAlgebra σ₀ d`, an integer `m > 0`, a continuous `κ : Fˣ →* Circle` with kernel
`LocalClassField.normSubgroup F E`, a basis `b : Module.Basis (Fin d) F E`, and `e₀ ≠ 0` in `E`
with `σ₀ e₀ = (−1)^{m(d−1)} e₀`.

In addition the statement assumes a global realization of `E/F` as in Henniart–Herb, §8.2 and
§8.4:

- number fields `K` and `L` (in `Type`) with a `K`-algebra structure on `L` and
  `σK : L ≃ₐ[K] L` with `IsCyclicAlgebra σK d`;
- every infinite place `w` of `K` splits in `L` with `σK` acting as the cyclic shift
  (`TraceFormula.IsCyclicShiftSplit K L w.Completion σK d`);
- a finite place `v₀` of `K`, a ring isomorphism `φ : K_{v₀} ≃+* F` that is a homeomorphism,
  and a ring isomorphism `ψ : K_{v₀} ⊗[K] L ≃+* E` with `ψ (a ⊗ 1) = φ a` in `E`, carrying
  `id ⊗ σK` to `σ₀`, and a homeomorphism for the module topology over `K_{v₀}`;
- for every finite set `S` of finite places of `K` and every `N : ℕ` there is a finite place
  `v ∉ S` of absolute norm at least `N` whose extended ideal `v 𝓞_L` is prime, that is, `v`
  is inert in `L`.

These are the data and four of the conclusions of `TraceFormula.CyclicFieldGlobalizationStatement`
(module `Langlands.TraceFormula.CyclicFieldGlobalizationStatement`), with `E` a field. The
theorem `TraceFormula.cyclicFieldGlobalization` (module
`Langlands.TraceFormula.CyclicFieldGlobalizationProof`) proves that statement, so such
data exist for every local `E/F` of this kind.

For every irreducible representation `τ` of `GL_m(E)` on `W : Type uW` with
`hτ : JacquetLanglands.IsSquareIntegrable τ`, the statement asserts that there are a type
`V : Type uV`, a representation `π` of `GL_{md}(F)` on `V`, a proof `hπ` of its admissibility,
an endomorphism `A` of `V` and a constant `c : ℂ` such that

1. `π` is irreducible and unitarizable (`IsUnitarizable π`);
2. `π` is generic: for some `r` with `r + 1 = md` and some unitary additive character `ψ'` of
   `F`, `Whittaker.IsGeneric ψ' r` holds for `π` reindexed along `finCongr`, as in
   `CyclicInductionDiscreteSeriesLiftStatement`;
3. `IsKappaIntertwiner κ π A`: `A ≠ 0` and `π(g) ∘ A = κ(det g) · A ∘ π(g)` for all `g`;
4. for every Haar measure `μG` on `GL_{md}(F)` and `μH` on `GL_m(E)` (Borel σ-algebras), every
   Schwartz–Bruhat function `φ'` on `GL_{md}(F)` supported in the regular semisimple set
   (`IsRegularSupported`) and every Schwartz–Bruhat function `f` on `GL_m(E)` supported in the
   elements whose image `restrictionEmbedding b m h` is regular semisimple, if
   `AreKappaMatching b κ σ₀ e₀ μG μH φ' f`, then

   `Character.distribution μH τ hτ.isAdmissible f = c * twistedDistribution μG π hπ A φ'`,

   that is, `tr τ(f) = c · tr(π(φ') ∘ A)`.

Items 1–3 are the corresponding parts of the conclusion of
`CyclicInductionDiscreteSeriesLiftStatement`. Item 4 differs from the identity in
`IsKappaLift` in two ways: the constant multiplies the twisted trace of `π` rather than the
trace of `τ`, as in Henniart–Herb's formula at the end of §8.11, and `c = 0` is not excluded.

## Remarks

- The conclusion concerns only the local fields `F` and `E`. The global hypotheses supply the
  setting of the argument of Henniart–Herb and can be ignored by a proof.
- With `c = 0` item 4 says that `tr τ(f) = 0` for every regularly supported `f` that has a
  regularly supported matching `φ'`. The module
  `Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftReduction` shows that
  `CyclicInductionDiscreteSeriesTraceNonvanishingStatement` and
  `CyclicInductionRegularTransferStatement` exclude this, and derives
  `CyclicInductionDiscreteSeriesLiftStatement` with constant `c⁻¹`.
- A single `c` serves all pairs of Haar measures. Replacing `μG` by `s • μG` for `s > 0`
  replaces the `κ`-orbital integrals of `φ'` and the operator `π(φ')` by their multiples by
  `s`, so `(φ', f)` match for `(s • μG, μH)` exactly when `(s φ', f)` match for `(μG, μH)`,
  and both sides of item 4 are unchanged in passing between the two. The same holds for `μH`.
  Henniart–Herb fix the measures, and their constant then serves all measures.

## The argument in the source

The notation of this section is that of Henniart–Herb, with `K`, `L`, `GL_m` over `L` and
`GL_{md}` over `K` in place of their `F`, `E`, `H` and `G`; `Z` denotes the scalar subgroup of
`GL_{md}`, which the embedding of `GL_m` over `L` into `GL_{md}` over `K` identifies with the
scalars of the base field inside the scalars of `GL_m` over `L`.

**Characters (§§8.2–8.3, §7.6).** Henniart–Herb fix a global idele class character `κ_𝔸` of
`K` whose kernel is the norm group of `L` and whose component at `v₀` is `κ` (§8.2), and a
unitary idele class character `χ` of `K` whose component `χ_{v₀}` at `v₀` is the restriction
of the central character of `τ` to `Fˣ` (§8.3). They put `χ' = χ · κ_𝔸^{md(d−1)/2}` (§7.6,
where the second factor is written `χ₀`; §§8.3 and 8.12 write `χ₀` for `χ_{v₀}`). Their tests
at a place `v` lie in `C_c^∞(GL_m(L_v), χ_v)` and `C_c^∞(GL_{md}(K_v), χ'_v)`: smooth
functions compactly supported modulo `Z(K_v)` that transform under `Z(K_v)` by `χ_v⁻¹` and
`χ'_v⁻¹`.

**Local tests (§§8.3–8.6, §7.7).** Write `σ` for `σK`, `H_v = GL_m(L ⊗_K K_v)` and
`G_v = GL_{md}(K_v)`, and `Λ(f_v, δ)` for the orbital integral of a test `f_v` on `H_v` at `δ`
(§7.2). At `v₀` Henniart–Herb take a pseudo-coefficient `f_{v₀}` of `τ` (§8.3). They choose two
distinct places `v₁` and `v₂` of `K`, different from `v₀`, that are inert and unramified in `L`
(§8.4). At `v₁` they take the matching pair `(φ_{v₁}, f_{v₁})` of Theorem 7.9: finite linear
combinations of matrix coefficients of supercuspidal representations, supported on elliptic
regular elements, with orbital integrals not identically zero; and an element `γ₁` at which the
orbital integral of `f_{v₁}` does not vanish. At `v₂` they take an element `γ₂` whose image in
`PGL_{md}(K_{v₂})` is elliptic strongly regular. At `v₀` they take a regular elliptic `γ₀`; the
choice of `γ₀` is discussed below. By weak approximation a global element `γ` of `GL_m(L)` close
to `γ₀`, `γ₁` and `γ₂` at `v₀`, `v₁` and `v₂` has a nonvanishing orbital integral of `f_{v₁}`
and an elliptic strongly regular image in `PGL_{md}(K_{v₂})`, hence in `PGL_{md}(K)` (§8.4). The
finite set `S` contains `v₀`, `v₁`, `v₂`, all infinite places, the places that ramify in `L` or
for `χ`, and the places where `γ` is not in the standard maximal compact subgroup. Outside `S`
the test is the function equal to `χ_v(z)⁻¹` on `z k` for scalars `z` and `k` in the standard
maximal compact subgroup, and zero elsewhere; its orbital integral at `γ` is positive (§8.5). At
a finite place `v` of `S` other than `v₀` and `v₁`, there is a compact open neighbourhood `U_v`
of `γ` in its centralizing torus such that the only conjugate of an element `δ` of `U_v` in
`K_vˣ U_v` is `δ` itself. Let `f̃_v` be the function equal to `χ_v(z)⁻¹` at `z h δ h⁻¹` (`z`
scalar, `h` in a small neighbourhood of `1`, `δ ∈ U_v`) and zero elsewhere. The test `f_v`
agrees with `f̃_v` on the support of `f̃_v`, has positive orbital integral at `γ`, and satisfies
condition (ii) of Theorem 3.8, so that it matches a function on `G_v` (§8.6). This compact open
construction is available only at finite places. At an infinite place `v`, which splits in `L`,
`H_v = GL_m(K_v)^d` is a Levi subgroup of `G_v`. There `f_v` is the constant term along a
parabolic subgroup with Levi component `H_v` of the average over a maximal compact subgroup of a
function `φ_v ∈ C_c^∞(G_v, χ'_v)` with nonzero orbital integral at `γ`. By the descent formula
of §7.7, `f_v` and `φ_v` match, and `Λ(f_v, γ)` is a nonzero multiple of the orbital integral of
`φ_v` at `γ`.

**The geometric side (§7.2, §7.7, §8.7).** Fix the tests at the places other than `v₂` and let
`U_{v₂}` range over the neighbourhoods inside a fixed one. Only finitely many conjugacy classes
of `GL_m(L)` modulo `Z(K)` then have nonzero orbital integrals against the product test.
Henniart–Herb shrink `U_{v₂}` until only classes that come from `γ` contribute to the geometric
side of Lemma 7.2 (§8.7). Precisely, the test at `v₂` can be taken supported in the
`G_{v₂}`-conjugates of `K_{v₂}ˣ U_{v₂}` (§8.6). So for `U_{v₂}` small enough every class with
nonzero contribution is conjugate in `G_{v₂}` to `zγ` for some `z ∈ K_{v₂}ˣ`. The strong
regularity of the image of `γ` in `PGL_{md}` means that `ζγ` is not conjugate to `γ` over an
algebraic closure for any root of unity `ζ ≠ 1`, so the characteristic polynomial of `γ` over
`K` is not a polynomial in `X^g` for any `g > 1`. The class and `zγ` have the same
characteristic polynomial over `K`, so `z^j ∈ K` for every `j` such that the coefficient of
`X^{md−j}` in the characteristic polynomial of `γ` is nonzero; these `j` have greatest common
divisor `1`, so `z ∈ Kˣ`. An element of `GL_{md}(K)` with the characteristic polynomial of the
regular semisimple element `zγ` is conjugate to it in `GL_{md}(K)`. Hence every contributing
class is, up to a factor in `Z(K)`, a `GL_m(L)`-conjugacy class contained in the
`GL_{md}(K)`-conjugacy class of `γ`. By §7.7 these are the `d` classes of `σ^i(γ)` for
`0 ≤ i < d`. With the measures transported by `σ` their volume terms are equal. At every place
`v ≠ v₀`, `Λ(f_v, σ^i(γ)) = Λ(f_v, γ)`:

- at `v₁` and at the finite places of `S` other than `v₀`, because `f_v` matches a function on
  `G_v`, and a function that matches has orbital integrals invariant under the Galois group
  (§4.4, Remark 2);
- at the infinite places, because the other side of the descent formula of §7.7, built from
  the orbital integral of `φ_v` and discriminants, takes the same value at `γ` and at
  `σ^i(γ)`, which are conjugate in `G_v` and exchanged by the automorphism `σ` of `H_v`;
- outside `S`, because the test there is invariant under `σ`.

The geometric side is therefore the common volume times
`∏_{v ≠ v₀} Λ(f_v, γ) · Σ_{i=0}^{d−1} Λ(f_{v₀}, σ^i(γ))`. The factors at `v ≠ v₀` are nonzero
by the choices above. Henniart–Herb state that the geometric side is nonzero by construction
(§8.7). Their choice of `γ₀` in §8.3 secures only `Λ(f_{v₀}, γ₀) ≠ 0`. The last factor is the
orbital integral at `γ` of `F_{v₀} = Σ_i f_{v₀} ∘ σ^i`, so `γ₀` should be chosen with
`Λ(F_{v₀}, γ₀) ≠ 0`. The reasoning of §8.3 applies to `F_{v₀}`:

- the orbital integrals of `F_{v₀}` vanish at the regular elements that are not elliptic,
  because those of the pseudo-coefficient `f_{v₀}` do;
- the trace of `F_{v₀}` in `τ` is the sum over `i` of the traces of `f_{v₀}` in the
  discrete series `τ ∘ σ^{−i}`. Each such trace is `1` or `0` according as `τ ∘ σ^{−i}` is or is
  not isomorphic to `τ`: when the central character of `τ ∘ σ^{−i}` differs from that of `τ` on
  `L_{v₀}ˣ`, the integral over the compact group `L_{v₀}ˣ / K_{v₀}ˣ` vanishes; otherwise the
  defining property of the pseudo-coefficient applies. Hence the trace is positive;
- by the Weyl integration formula some regular elliptic orbital integral of `F_{v₀}` is
  therefore nonzero.

Orbital integrals are locally constant on the regular elliptic set, and the elements that are
regular in `G_{v₀}` are dense in it. So `γ₀` can be taken regular in `G_{v₀}` with
`Λ(F_{v₀}, γ₀) ≠ 0`, and then `Λ(F_{v₀}, γ) ≠ 0` for `γ` close to `γ₀`.

**The cusp (§8.7).** Since the geometric side of Lemma 7.2 is nonzero, some cuspidal
automorphic representation of `GL_m` over `L` with character `χ` on the scalars `Z(𝔸_K)` has
nonzero trace against the product test, and hence nonzero trace at every place. Its component
at `v₀` is unitary and generic and has nonzero trace against the pseudo-coefficient `f_{v₀}`, so
it is isomorphic to `τ`.

**The comparison (§§8.8–8.11, Lemma 8.13).** The comparison of the simple trace formula for
`GL_m` over `L` with the `κ`-weighted simple trace formula for `GL_{md}` over `K`
(Theorem 7.7) is applied with the tests above kept at the places of `S` other than `v₀`,
with spherical variation outside `S` and with an arbitrary matching pair at `v₀`
(§§8.8–8.10). Rankin–Selberg pole separation (Lemmas 8.11 and 8.13) gives a cuspidal
automorphic representation of `GL_{md}` over `K` with central character `χ'` whose component
`π` at `v₀`, with the intertwiner `A` induced by multiplication by the global `κ`, satisfies
`tr τ(f_{v₀}) = c · tr(π(φ_{v₀}) ∘ A)` whenever `φ_{v₀}` and `f_{v₀}` have matching orbital
integrals, with `c` independent of that pair (end of §8.11). Unitarizability and genericity
of `π` come from its being a local component of a cuspidal automorphic representation.

**Passage to Schwartz–Bruhat tests (§7.6, last paragraph of §8.12).** Item 4 concerns
compactly supported tests, while the identity of §8.11 concerns tests with the central
characters `χ_{v₀}` and `χ'_{v₀}` on `Z(F) ≅ Fˣ`, the scalars of `GL_{md}(F)`, which are the
scalars `Fˣ ⊂ Eˣ` of `GL_m(E)`. For compactly supported `f` on `GL_m(E)` and `φ'` on
`GL_{md}(F)` Henniart–Herb put

`f̃(x) = ∫_{Z(F)} χ_{v₀}(z) f(zx) dz`,  `φ̃(x) = ∫_{Z(F)} χ'_{v₀}(z) φ'(zx) dz`.

The orbital integrals of `f̃` and `φ̃` at `γ` are the corresponding averages over `z` of the
orbital integrals at `zγ`. The transfer factor is covariant under the scalars,
`Δ(zγ) = κ(z)^{md(d−1)/2} Δ(γ)` for `z ∈ Z(F)` (§7.6, as in Lemma 4.2), and
`χ'_{v₀} = χ_{v₀} · κ^{md(d−1)/2}`; hence `f̃` and `φ̃` have matching orbital integrals whenever
`f` and `φ'` do (§7.6). The traces of `f̃` and `φ̃` are taken over `GL_m(E)/Z(F)` and
`GL_{md}(F)/Z(F)` with the quotients of the given Haar measures by `dz`. Since `χ_{v₀}` is the
central character of `τ` on `Z(F)`, the trace of `f̃` in `τ` equals `tr τ(f)`; since `χ'_{v₀}`
is the central character of `π` on `Z(F)` and `κ(det z) = κ(z)^{md} = 1` for `z ∈ Z(F)`, so that
`A` commutes with `π(z)`, the trace of `π(φ̃) ∘ A` equals `tr(π(φ') ∘ A)` (last paragraph of
§8.12). The identity of §8.11 for `(φ̃, f̃)` therefore gives item 4 for `(φ', f)`.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`.
§8.2 (printed p. 173), §§8.3–8.11 (printed pp. 174–178), the last paragraph of §8.12 and
Lemma 8.13 (printed pp. 178–179); Lemma 7.2 (printed pp. 162–163); §7.6 (printed
pp. 166–167); Theorem 7.7 and the split archimedean descent after it (printed pp. 167–169);
Theorem 7.9 (printed p. 172); Theorem 3.8 (printed p. 142); §4.4, Remark 2 (printed p. 149).
PDF page = printed page − 130.
[DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
