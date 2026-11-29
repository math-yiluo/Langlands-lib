# The simple local trace formula for pseudo-coefficients normalized on determinant slices

Module `Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterStatement`. It defines the
`Prop`-valued `Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterStatement.{u, uV}`.
The module states the result and does not prove it.

Sources: Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mém. SMF 124 (2011), cited as HL, for `E = F` and `σ = 1`: II.4.10,
Lemme 1 (printed p. 93), II.5.13, Définition (printed p. 113), and II.5.14, Proposition 2
(printed p. 115).

## The statement in words

Let `F : Type u` be a nonarchimedean local field (`[Field F] [ValuativeRel F]
[TopologicalSpace F] [IsNonarchimedeanLocalField F]`) with `[CharZero F]`, let `0 < n`, and
let `G = GL_n(F) = GeneralLinear n F` carry its Borel σ-algebra locally, with the instances
`LocalFieldTopology.generalLinear_t2Space`, `generalLinear_locallyCompactSpace` and
`generalLinear_totallyDisconnectedSpace`. Let `V : Type uV` be a complex vector space and
`π : Representation ℂ G V` with `hπ : IsAdmissible π`, `π.IsIrreducible` and
`JacquetLanglands.IsSquareIntegrable π`. Let `χ : Subgroup.center G →* ℂˣ` with
`HasCentralCharacterRep π χ`, let `μ` be a Haar measure on `G`, and let
`f : SchwartzBruhat G` satisfy clauses (a), (b) and (n) of
`Langlands.BaseChange.DeterminantSlicePseudoCoefficientExistenceStatement`, word for word:

- (a) `IsPseudoCoefficient μ χ π hπ f`;
- (b) for every `B : GeneralLinear.BlockShape n` with `2 ≤ B.length`, every irreducible
  admissible `Ξ : Representation ℂ (B.Levi F) X` on a complex vector space `X : Type uV`, and
  every proof `h` that `Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))`
  is admissible, `Character.distribution μ (…) h f = 0`;
- (n) `IsDeterminantSliceNormalized χ ⇑f`.

Then for every `γ : G` with `JacquetLanglands.IsRegularElliptic γ` and
`JacquetLanglands.determinantNorm F n γ = 1`, every Haar measure `μγ` on `glCentralizer γ` that
is right invariant, every `νγ` with `QuotientIntegration.IsCompatible (glCentralizer γ) μ μγ νγ`,
and every `θ : ℂ` with `JacquetLanglands.HasCharacterValue π hπ γ θ`, there is a real `c > 0`
with

  `orbitalIntegral γ νγ ⇑f = c * star θ`.

`HasCharacterValue π hπ γ θ` says that, for every Haar measure on `G`, the distribution
character of `π` equals `θ` times that measure on the test functions supported in some open
neighbourhood of `γ`: `θ` is the value at `γ` of Harish-Chandra's character function `Θ_π`.
`star θ` is the complex conjugate of `θ`. The constant `c` depends on the measures and on `γ`,
not on `θ`.

## Origin

HL work with functions in `C^∞_c(G, ω)`: smooth, compactly supported modulo the centre `Z`,
with `φ(zg) = ω(z)⁻¹ φ(g)`, whose traces are integrals over `G/Z`. For a unitary `ω`, II.4.10,
Lemme 1, is the simple local trace formula: for an elliptic `φ ∈ C^∞_c(G, ω)` (its orbital
integrals vanish at the regular non-elliptic elements) and every regular elliptic `γ`,

  `Λ(φ, γ) = Σ_{π'} Θ_{π'}(φ) · conj(Θ_{π'}(γ))`,

the sum running over the discrete series `π'` of `G` with central character `ω`. The orbital
integral `Λ(φ, γ)` is the integral of `φ(g⁻¹ γ g)` over `Z \ G`. By II.5.14, Proposition 2(2),
a pseudo-coefficient of a discrete series in the sense of II.5.13 is elliptic. For such a `φ`
only `π' ≅ π` contributes, with `Θ_π(φ) = 1`, so `Λ(φ, γ) = conj(Θ_π(γ))`.

The statement transports this to a compactly supported `f` normalized on determinant slices.
Put `G¹ = {g : |det g| = 1}` and `Z₀ = Z ∩ G¹`, choose a Haar measure `dz` on `Z`, and let
`f^χ(x) = ∫_Z f(zx) χ(z) dz` be the central average of `f` with weight `χ`. Then
`f^χ ∈ C^∞_c(G, χ)`, and `χ` is unitary because `IsSquareIntegrable π` includes a unitary
central character.

- Traces. For a representation `π'` of central character `χ`, the trace of `π'` at `f^χ`
  (integrated over `G/Z` with the quotient of `μ` by `dz`) is the trace at `f` relative to
  `μ`. By (a), `f^χ` is a pseudo-coefficient of `π` in the sense of HL, II.5.13. This uses the
  discrete series of central character `χ` whose carriers lie in universe `uV`, which is where
  (a) quantifies.
- Values on `G¹`. For `x ∈ G¹` and `z ∈ Z`, if `f(zx) ≠ 0`, then (n2), applied to `zx` and
  `z⁻¹`, gives `|det (zx)| = 1`, so `z ∈ Z₀`. By (n1), `f(zx) χ(z) = f(x)` for `z ∈ Z₀`. Hence
  `f^χ(x) = vol(Z₀) · f(x)`.
- Orbital integrals. If `|det γ| = 1`, every conjugate `g⁻¹ γ g` lies in `G¹`, so
  `f(g⁻¹ γ g) = vol(Z₀)⁻¹ f^χ(g⁻¹ γ g)`. For regular elliptic `γ`, `Z \ G_γ` is compact. The
  integral over `Z \ G` defining `Λ(f^χ, γ)` is the integral over `G_γ \ G` times
  `vol(Z \ G_γ)`. Every measure `νγ` compatible with `μ` and `μγ` is a positive multiple of the
  invariant measure on `G_γ \ G`. So `orbitalIntegral γ νγ ⇑f` is a positive multiple of
  `Λ(f^χ, γ) = conj(Θ_π(γ))`.

The hypothesis `|det γ| = 1` makes the second step apply on the whole orbit of `γ`. Every
neighbourhood of `1` contains a neighbourhood inside the open subgroup `G¹`. Clause (b) is not
used in this argument: by II.5.14, Proposition 2(1), its analogue holds for `f^χ` at the
representations induced from data whose central character extends `χ`. It is a hypothesis so
that the statement takes exactly the clauses (a), (b) and (n) of the existence statement; this
makes the statement weaker.

## Conventions

The definitions are used under their published names: `IsPseudoCoefficient` and
`HasCentralCharacterRep` (module `Langlands.BaseChange.PseudoCoefficient`),
`IsDeterminantSliceNormalized` (module
`Langlands.BaseChange.DeterminantSlicePseudoCoefficientStatement`),
`JacquetLanglands.IsSquareIntegrable` and `JacquetLanglands.determinantNorm` (module
`Langlands.JacquetLanglands.EssentiallySquareIntegrable`), `JacquetLanglands.HasCharacterValue`
(module `Langlands.JacquetLanglands.LocalCharacter`), `JacquetLanglands.IsRegularElliptic`
(module `Langlands.JacquetLanglands.RegularElliptic`), `glCentralizer`,
`leftQuotientMeasurableSpace` and `leftQuotient_borelSpace` (module
`Langlands.BaseChange.OrbitalIntegral`), `orbitalIntegral` (module
`Langlands.TraceFormula.TwistedOrbital`) and `QuotientIntegration.IsCompatible` (module
`Langlands.Analysis.Local.QuotientMeasure`).

## Sources

- Guy Henniart and Bertrand Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011). Retained source
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0` (PDF page = printed
  page + 8). II.4.10 and Lemme 1 (printed p. 93): elliptic functions, the normalization of
  `Λ(·, γ)` and the simple local trace formula, with the complex conjugate on `Θ_π(γ)`;
  II.5.13, Définition (printed p. 113): pseudo-coefficients in `C^∞_c(G, χ)`; II.5.14,
  Proposition 2 (printed p. 115): pseudo-coefficients are elliptic and their traces vanish on
  the properly induced representations.
