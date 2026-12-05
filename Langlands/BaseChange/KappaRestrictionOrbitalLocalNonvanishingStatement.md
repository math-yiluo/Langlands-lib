# Nonvanishing of `κ`-orbital integrals near a regular element of `GL_m(E)`

The module `Langlands.BaseChange.KappaRestrictionOrbitalLocalNonvanishingStatement` states, as
the proposition `KappaRestrictionOrbitalLocalNonvanishingStatement.{u, v}`, that a nonzero
`κ`-orbital integral at a regular semisimple element `restrictionEmbedding b m h₀` stays nonzero
at `restrictionEmbedding b m h` for all `h` in a neighbourhood of `h₀` in `GL_m(E)`. This is
Harish-Chandra's local constancy of orbital integrals on the regular semisimple set, in the
`κ`-weighted form. The module states this and does not prove it.

## Notation (Library)

- `LocalClassField.normSubgroup F E` (module `Langlands.ClassFieldTheory.Local.Norms`): the
  subgroup `N_{E/F}(E^×)` of `F^×`.
- `restrictionEmbedding b m : GL_m(E) →* GL_{md}(F)` (module
  `Langlands.BaseChange.CyclicInductionTransfer`): Henniart–Herb's embedding (their 3.1),
  induced by the identification of `E` with `F^d` through the `F`-basis `b` of `E`.
- `IsRegularSemisimple γ` (module `Langlands.JacquetLanglands.RegularElliptic`): the
  characteristic polynomial of `γ` is separable. `glCentralizer γ` (module
  `Langlands.BaseChange.OrbitalIntegral`): the centralizer of `γ` in `GL_n(F)`.
- `IsCompatible (glCentralizer γ) μ μγ νγ` (namespace `Langlands.QuotientIntegration`): `νγ`
  is a nonzero, regular, right-invariant measure on the quotient `glCentralizer γ \ GL_n(F)`
  satisfying the Weil formula with `μ` and `μγ`.
- `kappaOrbitalIntegral κ γ νγ f` (module `Langlands.BaseChange.CyclicInductionTransfer`):
  Henniart–Herb's `κ`-orbital integral `∫_{G_γ\G} f(g⁻¹ γ g) κ(det g) dνγ(g)` when `κ ∘ det` is
  trivial on the centralizer `G_γ`, and `0` otherwise.
- `SchwartzBruhat (GeneralLinear n F)` (namespace `Langlands.HarmonicAnalysis`): locally
  constant compactly supported functions `GL_n(F) → ℂ`.

## Statement

The universes are `u` for the field `F` and `v` for the field `E`.

Let `F : Type u` be a nonarchimedean local field of characteristic zero and `E : Type v` a
nonarchimedean local field that is a finite-dimensional `F`-algebra with its module topology.
Let `d` and `m` be natural numbers, `b : Module.Basis (Fin d) F E` an `F`-basis of `E`, and
`κ : Fˣ →* Circle` a continuous character with kernel `LocalClassField.normSubgroup F E`. The
statement introduces the instances `T2Space`, `LocallyCompactSpace` and
`TotallyDisconnectedSpace` on `GL_{md}(F)` (lemmas `LocalFieldTopology.generalLinear_*`) and the
Borel σ-algebra on `GL_{md}(F)`.

Let `φ` be a Schwartz–Bruhat function on `GL_{md}(F)` and `h₀ ∈ GL_m(E)` such that
`γ₀ = restrictionEmbedding b m h₀` is regular semisimple. Assume that for some Haar measure `μ`
on `GL_{md}(F)`, some right-invariant Haar measure `μ₀` on `glCentralizer γ₀` and some measure
`ν₀` on the quotient compatible with them,

`kappaOrbitalIntegral κ γ₀ ν₀ φ ≠ 0`.

Then there is an open set `U ⊆ GL_m(E)` containing `h₀` such that for every `h ∈ U`, the
element `γ = restrictionEmbedding b m h` is regular semisimple and
`kappaOrbitalIntegral κ γ νh φ ≠ 0` for every Haar measure `μ'` on `GL_{md}(F)`, every
right-invariant Haar measure `μh` on `glCentralizer γ` and every quotient measure `νh`
compatible with `μ'` and `μh`.

The neighbourhood is taken in `GL_m(E)` with its topology as a local field group, and the
measures at the points of `U` are arbitrary, not tied to `μ`, `μ₀` and `ν₀`. Changing the Haar
measures multiplies a compatible quotient measure by a positive constant, so the conclusion at
`h` is equivalent to nonvanishing for one compatible choice.

## Sources and correspondence

- Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples `p`-adiques*, in
  Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur un corps local*
  (1984), `bdkv-1984-representations-local-field`, SHA-256
  `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3`, A.2.c, printed p. 48:
  in the global argument for the density theorem, the orbital integrals are locally constant on
  the regular set of `G_S`, so a nonzero orbital integral at a regular element stays nonzero at
  every regular element close to it, in particular at a nearby global elliptic element.
- Harish-Chandra, *Harmonic Analysis on Reductive `p`-adic Groups*, notes by G. van Dijk,
  Lecture Notes in Mathematics 162 (1970),
  `harish-chandra-1970-harmonic-analysis-reductive-p-adic-groups`, SHA-256
  `ee1c9f81c8b1dc9e6c4d8d4831fde6ac5bc8ebf74417fd54f114923ef5cda248`, Lemma 19 and its
  Corollary, printed pp. 52–55 (compactness: for compact sets `ω_Γ` of regular elements of a
  Cartan subgroup `Γ` and `ω_G ⊆ G`, the conjugates `x⁻¹ ω_Γ x` meet `ω_G` only for `x` in a set
  compact modulo `Γ`), and Lemma 20, printed p. 55 (the map `(x, y) ↦ x y x⁻¹` from
  `G × Γ'` to `G` is submersive).
- Kottwitz, *Harmonic analysis on reductive `p`-adic groups and Lie algebras*, in
  Arthur–Ellwood–Kottwitz (eds.), *Harmonic Analysis, the Trace Formula, and Shimura
  Varieties*, Clay Math. Proc. 4 (2005), `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`,
  SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`, Theorem 17.11
  and its proof, printed p. 467: for a maximal torus `T` and a locally constant weight `v` that is
  invariant under left translation by `T`, the weighted orbital integral
  `X ↦ ∫_{T\G} f(g⁻¹ X g) v(g) dġ` is locally constant on the regular elements of the Lie
  algebra of `T`. The proof uses only Harish-Chandra's compactness lemma and the local
  constancy of `(X, g) ↦ f(g⁻¹ X g)`, and applies verbatim on the group.
- Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
  fondamental*, Canad. J. Math. 43 (1991),
  `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`, Lemme III.1 and its
  proof, printed pp. 858–859: the lemma concerns the `ε`-orbital integrals at the elements of
  `H = GL_m(E)` that are regular in `G = GL_{md}(F)`, and its proof adapts the argument of
  Deligne–Kazhdan–Vignéras.

The statement is derived: it is the `κ`-weighted local constancy at a regular semisimple point,
in the form used when the argument of Deligne–Kazhdan–Vignéras is run with elements of
`GL_m(E)`. No source prints it in this form.

## Why it is true (sketch)

The following outline is explanation only; the module proves nothing.

`E` acts on `F^{md}` through `restrictionEmbedding`, by scalars of `GL_m(E)`, and these
scalars commute with `γ = restrictionEmbedding b m h`. When `γ` is regular semisimple its
centralizer is `F[γ]^×` for the maximal commutative subalgebra `F[γ]`, which therefore contains
`E` and equals `E[h]`. So the centralizer lies in `GL_m(E)`, where `det` over `F` is the norm
from `E` of `det` over `E`, and `κ ∘ det` is trivial on it. Hence the `κ`-orbital integral at
every regular semisimple `γ` of this form is the integral `∫_{G_γ\G} φ(g⁻¹ γ g) κ(det g) dνγ`.

Regular semisimplicity is an open condition (nonvanishing of the discriminant of the
characteristic polynomial) and `restrictionEmbedding b m` is continuous, so it holds near `h₀`.
Let `T` be the centralizer of `γ₀`. The map `(t, x) ↦ x⁻¹ t x` from `T_reg × G` to `G` is open
at `(γ₀, 1)` (Harish-Chandra's submersion lemma), so every regular semisimple `γ` near `γ₀` is
`x⁻¹ t x` with `t ∈ T_reg` near `γ₀` and `x` near `1`. Transporting the measures along the
conjugation gives `O^κ_γ(φ) = κ(det x)^{±1} O^κ_t(φ)`, and `κ(det x) = 1` for `x` near `1`
because `κ` is continuous and `F^×` is totally disconnected with open kernel `N_{E/F}(E^×)`.
By Harish-Chandra's compactness lemma, for `t` in a compact neighbourhood of `γ₀` in `T_reg`
the function `(t, g) ↦ φ(g⁻¹ t g)` is supported in a set compact modulo `T`; being locally
constant, it is then independent of `t` near `γ₀`, so `t ↦ O^κ_t(φ)` is constant near `γ₀`
(the weight `κ ∘ det` is left `T`-invariant). Hence the `κ`-orbital integral is nonzero near
`γ₀`, for the transported measures and so for all compatible measures.
