# Elliptic orbital integrals of an elliptic pseudo-coefficient of GL_n

Module `Langlands.BaseChange.EllipticPseudoCoefficientOrbitalStatement`. It defines the
`Prop`-valued `Langlands.BaseChange.EllipticPseudoCoefficientOrbitalStatement.{u, uV}`. The
module states the result and does not prove it.

Sources: Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mém. SMF 124 (2011), cited as HL, for `E = F` and `σ = 1`:
II.4.10, Lemme 1 (printed p. 93), and II.5.13, Définition (printed p. 113). Kazhdan,
*Cuspidal geometry of p-adic groups*, J. Analyse Math. 47 (1986), Theorem K (printed p. 7),
in the compact-centre setting.

## The statement in words

Let `F : Type u` be a nonarchimedean local field (`[Field F] [ValuativeRel F]
[TopologicalSpace F] [IsNonarchimedeanLocalField F]`) with `[CharZero F]`, let `0 < n`, and
let `G = GL_n(F) = GeneralLinear n F` carry its Borel σ-algebra locally, with the instances
`LocalFieldTopology.generalLinear_t2Space`, `generalLinear_locallyCompactSpace` and
`generalLinear_totallyDisconnectedSpace`. Let `V : Type uV` be a complex vector space and
`π : Representation ℂ G V` with `hπ : IsAdmissible π`, `π.IsIrreducible` and
`JacquetLanglands.IsSquareIntegrable π`. Let `χ : Subgroup.center G →* ℂˣ` with
`HasCentralCharacterRep π χ`, let `μ` be a Haar measure on `G`, and let
`f : SchwartzBruhat G` satisfy

- `IsPseudoCoefficient μ χ π hπ f`: the character of `π` takes the value `1` at `f`, and the
  character of every irreducible admissible tempered representation with central character
  `χ` (carrier in `Type uV`) that is not isomorphic to `π` vanishes at `f`, all relative to
  `μ`;
- `OrbitalIntegralsVanishOffElliptic μ ⇑f`: the orbital integrals of `f` vanish at every
  regular semisimple element that is not regular elliptic, for every right Haar measure on
  its centralizer and every compatible quotient measure.

Then for every Haar measure `μZ` on the centre `Z = Subgroup.center G` (with the σ-algebra
induced from `G`), every `γ : G` with `JacquetLanglands.IsRegularElliptic γ`, every Haar
measure `μγ` on `glCentralizer γ` that is right invariant, every `νγ` with
`QuotientIntegration.IsCompatible (glCentralizer γ) μ μγ νγ`, and every `θ : ℂ` with
`JacquetLanglands.HasCharacterValue π hπ γ θ`, there is a real `c > 0` with

  `∫ z, χ(z) · orbitalIntegral γ νγ (fun x => f (z * x)) ∂μZ = c * star θ`.

The integrand at `z` is `χ(z)` times the orbital integral at `γ` of the left translate
`x ↦ f(z x)` of `f`; by Fubini the left side is the orbital integral at `γ` of the central
average `f^χ(x) = ∫_Z χ(z) f(z x) dμZ(z)`. `θ` is the value at `γ` of Harish-Chandra's
character function `Θ_π`, and `star θ` its complex conjugate. The constant `c` depends on the
measures and on `γ`, not on `θ`.

## Origin

HL work with the space `C^∞_c(G, ω)` of locally constant functions compactly supported modulo
`Z` with `φ(z g) = ω(z)⁻¹ φ(g)`, whose traces are integrals over `G/Z`. HL II.5.13,
Définition, calls `φ ∈ C^∞_c(G, χ)` a pseudo-coefficient of a tempered irreducible `π` with
central character `χ` when its trace is `1` at `π` and `0` at every other tempered irreducible
representation with central character `χ`. HL II.4.10 calls `φ` elliptic when its orbital
integrals vanish at the regular non-elliptic elements, and Lemme 1 there is the simple local
trace formula: for a unitary `ω` and an elliptic `φ ∈ C^∞_c(G, ω)`, at every regular elliptic
`γ`,

  `Λ(φ, γ) = Σ_{π'} Θ_{π'}(φ) · conj(Θ_{π'}(γ))`,

the sum running over the discrete series `π'` of `G` with central character `ω`, where
`Λ(φ, γ) = ∫_{Z\G} φ(g⁻¹ γ g) dḡ`. Kazhdan's Theorem K is the compact-centre analogue for a
pseudo-coefficient: part (a) gives `h_π` in the space `A(G)` of functions with vanishing
non-elliptic orbital integrals, with `Tr π'(h_π) = δ_{π π'}` at the tempered irreducible `π'`,
and part (b) gives the orbital integrals of `h_π` at the regular elliptic elements as the
character of `π`. As printed, part (b) has no complex conjugate. The statement follows HL's
convention, with the conjugate; for a finite group with counting measure the
pseudo-coefficient is `h_π = |G|⁻¹ conj(χ_π)`, whose orbital integral at `x` is
`conj(χ_π(x))`.

The statement is this identity for the central average of a compactly supported
pseudo-coefficient. Let `f` be as above and `f^χ(x) = ∫_Z χ(z) f(z x) dμZ(z)`.

- `f^χ ∈ C^∞_c(G, χ)`: `f^χ(z' x) = χ(z')⁻¹ f^χ(x)` by invariance of `μZ`, and `f^χ` is
  locally constant with support compact modulo `Z`. `χ` is unitary because
  `IsSquareIntegrable π` includes a unitary central character.
- Traces. Give `Z\G` the quotient `dḡ` of `μ` by `μZ`. For a representation `π'` with central
  character `χ`, `π'(z g) = χ(z) π'(g)`, so `∫_{Z\G} f^χ(g) π'(g) dḡ = ∫_G f(g) π'(g) dμ(g)`:
  the trace of `π'` at `f^χ` is the trace at `f` relative to `μ`. Every discrete series with
  central character `χ` is tempered and has a model on a carrier in `Type uV` (it has
  countable dimension), so `IsPseudoCoefficient μ χ π hπ f` gives that `f^χ` is a
  pseudo-coefficient of `π` in the sense of HL II.5.13.
- Ellipticity. For `z ∈ Z` and a regular semisimple `δ`, `z δ` is regular semisimple with the
  same centralizer, and it is regular elliptic exactly when `δ` is. So the orbital integrals
  of `f^χ = ∫_Z χ(z) f(z ·) dμZ(z)` at the regular non-elliptic elements vanish, and `f^χ` is
  elliptic.
- Lemme 1 for `f^χ`: only `π' ≅ π` contributes, with `Θ_π(f^χ) = 1`, so
  `Λ(f^χ, γ) = conj(Θ_π(γ)) = star θ`.
- Measures. For regular elliptic `γ`, `G_γ = F[γ]ˣ` with `F[γ]` a field of degree `n`, so
  `Z\G_γ` is compact. The integrand `g ↦ f^χ(g⁻¹ γ g)` is left `G_γ`-invariant, so integrating
  over `Z\G` in two steps gives `Λ(f^χ, γ) = vol(Z\G_γ) · ∫_{G_γ\G} f^χ(g⁻¹ γ g) dνγ(g)`, where
  `vol` is taken for the quotient of `μγ` by `μZ` and `νγ` is the quotient of `μ` by `μγ`
  (the measure determined by `IsCompatible`). The integrand
  `(z, g) ↦ χ(z) f(z g⁻¹ γ g)` has compact support in `Z × G_γ\G`, and Fubini gives
  `∫_{G_γ\G} f^χ(g⁻¹ γ g) dνγ(g) = ∫_Z χ(z) orbitalIntegral γ νγ (f(z ·)) dμZ(z)`.

Hence the statement holds with `c = vol(Z\G_γ)⁻¹ > 0`.

## Conventions

The definitions are used under their published names: `IsPseudoCoefficient` and
`HasCentralCharacterRep` (module `Langlands.BaseChange.PseudoCoefficient`),
`OrbitalIntegralsVanishOffElliptic` (module `Langlands.BaseChange.EllipticOrbitalIntegral`),
`JacquetLanglands.IsSquareIntegrable` (module
`Langlands.JacquetLanglands.EssentiallySquareIntegrable`),
`JacquetLanglands.HasCharacterValue` (module `Langlands.JacquetLanglands.LocalCharacter`),
`JacquetLanglands.IsRegularElliptic` (module `Langlands.JacquetLanglands.RegularElliptic`),
`glCentralizer`, `leftQuotientMeasurableSpace` and `leftQuotient_borelSpace` (module
`Langlands.BaseChange.OrbitalIntegral`), `orbitalIntegral` (module
`Langlands.TraceFormula.TwistedOrbital`) and `QuotientIntegration.IsCompatible` (module
`Langlands.Analysis.Local.QuotientMeasure`). The measure `μZ` lives on the subtype
`Subgroup.center G` with its subspace topology and induced σ-algebra.

## Sources

- Guy Henniart and Bertrand Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011). Retained source
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0` (PDF page = printed
  page + 8). II.4.10 and Lemme 1 (printed p. 93): elliptic functions, the normalization of
  `Λ(·, γ)` over the quotient by the centre, and the simple local trace formula with the
  complex conjugate on `Θ_π(γ)`; II.5.13, Définition (printed p. 113): pseudo-coefficients in
  `C^∞_c(G, χ)`, tested on the tempered representations with central character `χ`.
- David Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse Math. 47 (1986), 1–36.
  Source `kazhdan-1986-cuspidal-geometry`, SHA-256
  `06821a391bee5ae07e42cd1c5dfacb0a040f1e6bf0a636c88401309a35b3a886` (PDF page = printed
  page). Theorem K (printed p. 7): pseudo-coefficients of square-integrable representations
  and their orbital integrals at the regular elliptic elements, for a group with compact
  centre; the space `A(G)` (printed p. 2).
