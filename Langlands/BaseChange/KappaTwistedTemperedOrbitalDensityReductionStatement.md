# The tempered density of `κ`-twisted traces from four statements

The module `Langlands.BaseChange.KappaTwistedTemperedOrbitalDensityReductionStatement` states,
as the proposition `KappaTwistedTemperedOrbitalDensityReductionStatement.{u, v, uW, uV}`, the
implication

`KappaTwistedTemperedTraceVanishingStatement.{u, uW, uV} →`
`KappaTrivialCentralizerRestrictionStatement.{u, v} →`
`KappaRestrictionOrbitalLocalNonvanishingStatement.{u, v} →`
`KappaRestrictionOrbitalDetectionStatement.{u, v, uV} →`
`KappaTwistedTemperedOrbitalDensityStatement.{u, v, uW}`.

The universes are `u` for the base field `F`, `v` for the extension `E`, `uW` for the spaces of
the tempered representations in the hypothesis of the conclusion, and `uV` for the spaces of
the irreducible representations through which the argument passes. The module states the
implication and does not prove it.

## The premises

Each premise is a proposition of the module of the same name in `Langlands.BaseChange`.

- `KappaTwistedTemperedTraceVanishingStatement.{u, uW, uV}`: for `0 < n`, `0 < d` and a
  continuous `κ : F^× → S¹` with `κ ^ d = 1`, if the `κ`-twisted traces
  `twistedDistribution μ π hπ A φ` of a Schwartz–Bruhat function `φ` on `GL_n(F)` vanish at
  every irreducible admissible tempered `π` on a space in `Type uW` and every `A` with
  `IsKappaIntertwiner κ π A`, they vanish at every irreducible admissible `π` on a space in
  `Type uV`.
- `KappaTrivialCentralizerRestrictionStatement.{u, v}`: for `E/F` cyclic of degree `d` and `κ`
  with kernel `N_{E/F}(E^×)`, a regular semisimple `γ ∈ GL_n(F)` with `κ ∘ det` trivial on its
  centralizer forces `d ∣ n`, and for every `F`-basis `b` of `E` such a `γ ∈ GL_{md}(F)` is
  conjugate to `restrictionEmbedding b m h` for some `h ∈ GL_m(E)`.
- `KappaRestrictionOrbitalLocalNonvanishingStatement.{u, v}`: if the `κ`-orbital integral of
  `φ` at a regular semisimple `restrictionEmbedding b m h₀` is nonzero for one compatible choice
  of measures, then on an open neighbourhood `U` of `h₀` in `GL_m(E)` every
  `restrictionEmbedding b m h` is regular semisimple with nonzero `κ`-orbital integral for every
  compatible choice of measures.
- `KappaRestrictionOrbitalDetectionStatement.{u, v, uV}`: for `E/F` cyclic of degree `d`,
  `m > 0` and `κ` continuous with kernel `N_{E/F}(E^×)`, if the `κ`-twisted traces of `φ` on
  `GL_{md}(F)` vanish at every irreducible admissible representation on a space in `Type uV`,
  then on no nonempty open set `U ⊆ GL_m(E)` whose image consists of regular semisimple
  elements are the `κ`-orbital integrals of `φ` nonzero at every point for every compatible
  choice of measures.

The conclusion `KappaTwistedTemperedOrbitalDensityStatement.{u, v, uW}` is Waldspurger,
*Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*,
Canad. J. Math. 43 (1991), Lemme III.1, for every regular semisimple element: if the
`κ`-twisted traces of `φ` vanish at the irreducible admissible tempered representations of
`GL_n(F)`, its `κ`-orbital integrals vanish at every regular semisimple element.

## How the conclusion follows

Fix the data of the conclusion: `E/F` cyclic of degree `d` with generator `σ`, `0 < n`, `κ`
continuous with kernel `N_{E/F}(E^×)`, a Haar measure `μ` and a Schwartz–Bruhat function `φ`
on `GL_n(F)` whose `κ`-twisted traces vanish at the tempered irreducible representations, a
regular semisimple `γ` and compatible measures `μγ`, `νγ`.

1. If `κ ∘ det` is not trivial on the centralizer of `γ`, then `kappaOrbitalIntegral` is `0`
   by definition. Assume it is trivial.
2. `d = [E : F]` is positive, and `κ ^ d = 1` because `x^d = N_{E/F}(x)` for `x ∈ F^×`. The
   first premise turns the hypothesis on tempered representations into the vanishing of the
   `κ`-twisted traces at every irreducible admissible representation on a space in `Type uV`.
3. The second premise gives `d ∣ n`, so `n = m d` with `m > 0`, and, for an `F`-basis `b` of
   `E` indexed by `Fin d`, elements `g ∈ GL_n(F)` and `h₀ ∈ GL_m(E)` with
   `g⁻¹ γ g = restrictionEmbedding b m h₀`. This element is regular semisimple.
4. Suppose the `κ`-orbital integral at `γ` is nonzero. Transporting `μγ` and `νγ` along
   conjugation by `g` gives compatible measures at `restrictionEmbedding b m h₀`, and the
   `κ`-orbital integral there is `κ(det g)^{±1}` times the one at `γ`, hence nonzero.
5. The third premise gives an open `U ∋ h₀` on which the images are regular semisimple with
   nonzero `κ`-orbital integrals for all compatible measures. This contradicts the fourth
   premise, applied with the vanishing obtained in step 2.

## Sources and provenance

The implication is internal to the Library: it records how Waldspurger's Lemme III.1
(`waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
`7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`, printed pp. 858–859)
follows from the four premises, by the adaptation of the argument of Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples `p`-adiques* (1984), A.2
(`bdkv-1984-representations-local-field`, SHA-256
`c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3`, printed pp. 45–49), that
Waldspurger proposes. Variante 1 of A.2.a (printed pp. 45–46) is the untwisted form of the first
premise, and A.2.c–d (printed pp. 46–49) the untwisted form of the third and fourth. The
reduction to the elements of `GL_m(E)` follows Henniart–Herb, *Automorphic induction for
`GL(n)`* (1995), end of 3.9 (`henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`, printed pp. 143–144).
