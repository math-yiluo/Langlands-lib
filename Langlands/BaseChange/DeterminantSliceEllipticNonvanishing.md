# Elliptic orbital nonvanishing for pseudo-coefficients normalized on determinant slices

Module `Langlands.BaseChange.DeterminantSliceEllipticNonvanishing`. It defines the
`Prop`-valued `Langlands.BaseChange.DeterminantSliceEllipticNonvanishingStatement.{u, uV}`.
The module states the result and does not prove it.

Sources: Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mém. SMF 124 (2011), cited as HL, for `E = F` and `σ = 1`: II.6.7
(printed p. 123), II.4.10, Lemme 1 (printed p. 93), and II.5.14, Proposition 2 (printed
p. 115).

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

- (a) `IsPseudoCoefficient μ χ π hπ f`;
- (b) for every `B : GeneralLinear.BlockShape n` with `2 ≤ B.length`, every irreducible
  admissible `Ξ : Representation ℂ (B.Levi F) X` on a complex vector space `X : Type uV`, and
  every proof `h` that `Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))`
  is admissible, `Character.distribution μ (…) h f = 0`;
- (n) `IsDeterminantSliceNormalized χ ⇑f`.

Then

- (d) there is `U ∈ nhds (1 : G)` such that for every regular elliptic `γ ∈ U`
  (`JacquetLanglands.IsRegularElliptic γ`), every Haar measure `μγ` on `glCentralizer γ` that
  is right invariant, and every `νγ` with
  `QuotientIntegration.IsCompatible (glCentralizer γ) μ μγ νγ`, the orbital integral
  `orbitalIntegral γ νγ ⇑f` is nonzero.

Clauses (a), (b), (n) and (d) are those of
`Langlands.BaseChange.DeterminantSlicePseudoCoefficientExistenceStatement`, word for word and
with the same data. That statement asserts the existence of an `f` with all four clauses; this
one asserts that (a), (b) and (n) imply (d). With it, the existence statement follows from an
`f` with (a), (b) and (n) alone. The universe of the carriers `V`, of the tempered
representations in (a) and of `X` in (b) is `uV`, as in the existence statement.

## Origin

HL prove the nonvanishing in II.6.7 for a pseudo-coefficient `f₀ ∈ C^∞_c(G, ω)` (smooth,
compactly supported modulo the centre, `f₀(zg) = ω(z)⁻¹ f₀(g)`) of a discrete series `τ₀` of
central character `ω`. By II.5.14, Proposition 2, `f₀` is elliptic: its orbital integrals vanish
at the regular non-elliptic elements. The simple local trace formula, II.4.10, Lemme 1, then
gives `Λ(f₀, γ) = Θ_{τ₀}(f₀) · conj(Θ_{τ₀}(γ)) = conj(Θ_{τ₀}(γ))` at every regular elliptic
`γ`. HL then use that the character function `Θ_{τ₀}` is a nonzero constant on the regular
elliptic elements near `1`, which they derive from the Jacquet–Langlands correspondence.

The statement here transports this to a compactly supported `f` normalized on determinant
slices. Put `Z = Subgroup.center G`, `G¹ = {g : |det g| = 1}` and `Z₀ = Z ∩ G¹`, and let
`f^χ(x) = ∫_Z f(zx) χ(z) dz` be the central average of `f` with weight `χ`, which lies in
`C^∞_c(G, χ)`.

- For a representation of central character `χ`, the trace at `f^χ` (integrated over `G/Z`
  with the quotient of `μ` by `dz`) is the trace at `f`. By (a), `f^χ` is a pseudo-coefficient
  of `π` in the sense of HL, II.5.13, so the argument of HL applies to it.
- For `x ∈ G¹`, the normalization gives `f^χ(x) = vol(Z₀) · f(x)`. By (n2), `f(zx) ≠ 0` forces
  `z ∈ Z₀`, and by (n1), `f(zx) χ(z) = f(x)` there.
- A regular elliptic `γ` near `1` lies in the open subgroup `G¹`, with all its conjugates. Its
  centralizer contains `Z` with compact quotient. The orbital integral of `f` at `γ` is
  therefore a positive multiple of HL's `Λ(f^χ, γ)`. The factor depends only on the measures.

Clause (b) is not needed for this argument: by HL, II.5.14, Proposition 2, it holds for `f^χ`
on the representations whose central character is `χ`. It is part of the hypotheses so that
the statement takes exactly the clauses (a), (b) and (n) of the existence statement.

## Conventions

The definitions are used under their published names: `IsPseudoCoefficient` and
`HasCentralCharacterRep` (module `Langlands.BaseChange.PseudoCoefficient`),
`IsDeterminantSliceNormalized` (module
`Langlands.BaseChange.DeterminantSlicePseudoCoefficientStatement`),
`JacquetLanglands.IsSquareIntegrable` (module
`Langlands.JacquetLanglands.EssentiallySquareIntegrable`), `JacquetLanglands.IsRegularElliptic`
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
  page + 8). II.6.7 (printed p. 123): at the place `v₀`, nonvanishing of the orbital integral
  of a pseudo-coefficient at a regular elliptic element near `1`; II.4.10, Lemme 1 (printed
  p. 93): the simple local trace formula for elliptic functions; II.5.13 (printed p. 113): the
  definition of pseudo-coefficients in `C^∞_c(G, χ)`; II.5.14, Proposition 2 (printed p. 115):
  pseudo-coefficients are elliptic.
