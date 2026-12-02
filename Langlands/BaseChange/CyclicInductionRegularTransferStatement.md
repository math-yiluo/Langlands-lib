# Transfer of regularly supported functions for cyclic automorphic induction

Module `Langlands.BaseChange.CyclicInductionRegularTransferStatement`, namespace
`Langlands.BaseChange`. It states `CyclicInductionRegularTransferStatement.{u, v} : Prop`. The
statement is not proved here.

## Source

G. Henniart and R. Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`
(abbreviated HH; PDF page = printed page − 130): 3.8, the necessary condition on `f` and the
Theorem, printed p. 142 (PDF p. 12), with the notation of 3.1–3.6, printed pp. 139–141. HH say
that the Theorem "can be proven easily by standard techniques" and refer for the proof in
characteristic zero to R. Herb, *Matching theorems for twisted orbital integrals* (their
reference [Hr], Pacific J. Math.), adding that it is readily adapted to positive
characteristic.

## Statement

Write `GL_n(R)` for `GeneralLinear n R`. For every nonarchimedean local field `F : Type u` of
characteristic zero (`[Field F] [ValuativeRel F] [TopologicalSpace F]
[IsNonarchimedeanLocalField F] [CharZero F]`), every field `E : Type v` with `[Algebra F E]
[FiniteDimensional F E] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]`,
every `σ₀ : E ≃ₐ[F] E` and `d m : ℕ` with `IsCyclicAlgebra σ₀ d`, every `κ : Fˣ →* Circle` whose
kernel is `LocalClassField.normSubgroup F E`, every basis `b : Module.Basis (Fin d) F E`, every
`e₀ : E` with `e₀ ≠ 0` and `σ₀ e₀ = (−1)^{m(d−1)} e₀`, every Borel σ-algebra on `GL_{md}(F)` and
on `GL_m(E)`, and all Haar measures `μG` on `GL_{md}(F)` and `μH` on `GL_m(E)`:

- (i) for every `φ : SchwartzBruhat (GL_{md}(F))` with `IsRegularSupported φ` there is
  `f : SchwartzBruhat (GL_m(E))` such that `f h ≠ 0` implies
  `IsRegularSemisimple (restrictionEmbedding b m h)`, and
  `AreKappaMatching b κ σ₀ e₀ μG μH φ f`;
- (ii) for every `f : SchwartzBruhat (GL_m(E))` such that `f h ≠ 0` implies
  `IsRegularSemisimple (restrictionEmbedding b m h)`, and such that
  `IsKappaTransferCompatible b κ σ₀ e₀ μH f`, there is
  `φ : SchwartzBruhat (GL_{md}(F))` with `IsRegularSupported φ` and
  `AreKappaMatching b κ σ₀ e₀ μG μH φ f`.

The embedding `restrictionEmbedding`, the matching relation `AreKappaMatching` (through the
transfer factor `inductionTransferFactor` and the `κ`-orbital integral `kappaOrbitalIntegral`)
and the condition `IsKappaTransferCompatible` are defined, with their relation to HH 3.1–3.6
and 3.8, in `Langlands.BaseChange.CyclicInductionTransfer`; see its Markdown.
`SchwartzBruhat X` is the Library's space of locally constant compactly supported complex
functions (`Langlands.HarmonicAnalysis.SchwartzBruhat`), HH's `C^∞_c(X)`, applied to functions
through its coercion. `IsRegularSupported` is from
`Langlands.BaseChange.OrbitalIntegral`.

## Relation to HH's Theorem

**The data.** `IsCyclicAlgebra σ₀ d` (module `Langlands.BaseChange.Norm`) says that `E` has
dimension `d` over `F`, that `σ₀` has order `d`, and that the elements fixed by `σ₀` are those
of `F`; for a field `E` this says that `E/F` is a cyclic Galois extension of degree `d` with
generator `σ₀`. HH's `κ` is the character of `F^×` attached to `E/F` by local class field
theory, that is, a character with kernel `N_{E/F}(E^×)`; the hypothesis on `κ.ker` says this,
for the Library's norm group `LocalClassField.normSubgroup F E` (the range of the norm on
units). Such a `κ` has finite order `d`, so it takes values in the unit circle, and it is
continuous because the norm group of a finite extension is open in `F^×`; continuity is not
assumed separately. `[IsModuleTopology F E]` gives `E` its topology as a
finite-dimensional `F`-vector space, the topology of the local field `E`. HH take `m ≥ 1`; the
statement allows every `m : ℕ`.

**The constant `e₀`.** HH 3.3 choose `e₀` as in their Lemma 3.2: `e₀ Δ̃(γ) ∈ F` for all
`γ ∈ H ∩ G'`, and the proof of the Lemma picks `e₀` with `σ₀ e₀ = (−1)^{m(d−1)} e₀`. For `κ(e₀ Δ̃(γ))` to be defined, `e₀ Δ̃(γ)` must lie in `F^×`, so
`e₀ ≠ 0`. Conversely, if `e₀ Δ̃(γ) ∈ F^×` for one `γ ∈ H ∩ G'` (this set is not empty), then
applying `σ₀` and `σ₀(Δ̃(γ)) = (−1)^{m(d−1)} Δ̃(γ)` give `σ₀ e₀ = (−1)^{m(d−1)} e₀`. So the two
hypotheses on `e₀` describe exactly HH's admissible constants. Such `e₀` exist (HH, Lemma
3.2). Changing `e₀` multiplies the transfer factor by a constant (HH 3.7, Remarks), which
rescales the function produced in (i) and (ii).

**Supports.** HH's `C^∞_c(G')` and `C^∞_c(H ∩ G')` are the functions in `C^∞_c(G)` and
`C^∞_c(H)` whose supports lie in `G'` and in `H ∩ G' = {h ∈ H : the image of h is in G'}`.
`G'` is the set of `IsRegularSemisimple` elements (see the Markdown of
`Langlands.BaseChange.CyclicInductionTransfer`). For a locally constant function, `{f ≠ 0}`
is open and closed and equals the support (see the Markdown of
`Langlands.BaseChange.OrbitalIntegral`), so the conditions "`f h ≠ 0` implies ..." and
`IsRegularSupported φ` are HH's support conditions.

**The hypothesis of (ii).** HH's condition, for all `x ∈ G` and `γ ∈ H ∩ G'` with
`x⁻¹ γ x ∈ H`, is `IsKappaTransferCompatible`, with `γ'` the element of `H` whose image is
`x⁻¹ γ x`; the measure conventions are explained in the Markdown of the definitions module.
HH observe (3.8) that it is necessary for `f` to have a matching `φ`.

**Measures.** HH fix (3.5) the Haar measures of `G` and `H` that give `GL(n, R_F)` and
`GL(m, R_E)` measure one. The statement quantifies over all Haar measures `μG`, `μH`; every
Haar measure is a positive multiple of HH's. Replacing `μG` by `c μG` multiplies every compatible
quotient measure on `G_γ \ G`, hence every `κ`-orbital integral, by `c`; replacing `μH` by
`c μH` does the same for the orbital integrals on `H`. Rescaling the function produced by the
existential conclusion by the corresponding positive constant restores matching and does not
change the support conditions; `IsKappaTransferCompatible` is unchanged when `μH` is rescaled
(both sides are multiplied by the same constant). So the statement for all Haar measures is
equivalent to HH's with their fixed measures. These equivalences are mathematical remarks and
are not formalized.

**Characteristic zero.** The statement is restricted to `F` of characteristic zero, where
HH's reference [Hr] proves the Theorem. HH state the Theorem in every characteristic,
asserting that the proof adapts; the positive-characteristic case is not asserted here.

**Not included.** HH add after the Theorem that, for `κ` unramified, a stronger version holds
in characteristic zero (again citing [Hr]), with `φ` any element of `C^∞_c(G)` and `f` in
`C^∞_c(H)`. This module does not state it.

## Lean conventions

The left coset spaces carry the Borel σ-algebra through the local instances
`leftQuotientMeasurableSpace` (high priority) and `leftQuotient_borelSpace` of
`Langlands.BaseChange.OrbitalIntegral`, installed again in this module.

## Dependencies

`Langlands.BaseChange.CyclicInductionTransfer` (`restrictionEmbedding`, `AreKappaMatching`,
`IsKappaTransferCompatible`), and through it `Langlands.BaseChange.OrbitalIntegral`
(`IsRegularSupported`) and `Langlands.BaseChange.Norm` (`IsCyclicAlgebra`);
`Langlands.HarmonicAnalysis.Basic` (`SchwartzBruhat`);
`Langlands.ClassFieldTheory.Local.Norms` (`LocalClassField.normSubgroup`);
`Langlands.JacquetLanglands.IsRegularSemisimple`; Mathlib's `IsNonarchimedeanLocalField` and
`IsModuleTopology`.
