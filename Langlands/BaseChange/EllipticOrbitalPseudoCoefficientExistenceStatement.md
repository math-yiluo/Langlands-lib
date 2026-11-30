# A pseudo-coefficient of a discrete series of GL_n with known elliptic orbital integrals

Module `Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceStatement`. It defines
the `Prop`-valued
`Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceStatement.{u, uV}`. The module
states the result and does not prove it.

Sources: Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mém. SMF 124 (2011), cited as HL, for `E = F` and `σ = 1`:
II.4.10, Lemme 1 (printed p. 93), II.5.13, Définition and Proposition (printed pp. 113–114),
and II.5.14, Proposition 2 (2) (printed p. 115, proof pp. 115–117). Kazhdan, *Cuspidal
geometry of p-adic groups*, J. Analyse Math. 47 (1986), Theorem K (printed p. 7), in the
compact-centre setting.

## The statement in words

Let `F : Type u` be a nonarchimedean local field (`[Field F] [ValuativeRel F]
[TopologicalSpace F] [IsNonarchimedeanLocalField F]`) with `[CharZero F]`, let `0 < n`, and
let `G = GL_n(F) = GeneralLinear n F` carry its Borel σ-algebra locally, with the instances
`LocalFieldTopology.generalLinear_t2Space`, `generalLinear_locallyCompactSpace` and
`generalLinear_totallyDisconnectedSpace`. Let `V : Type uV` be a complex vector space and
`π : Representation ℂ G V` with `hπ : IsAdmissible π`, `π.IsIrreducible` and
`JacquetLanglands.IsSquareIntegrable π`. Let `χ : Subgroup.center G →* ℂˣ` with
`HasCentralCharacterRep π χ`, and let `μ` be a Haar measure on `G`. Then there is
`f : SchwartzBruhat G` such that

- `IsPseudoCoefficient μ χ π hπ f`: the character of `π` takes the value `1` at `f`, and the
  character of every irreducible admissible tempered representation with central character
  `χ` (carrier in `Type uV`) that is not isomorphic to `π` vanishes at `f`, all relative to
  `μ`; and
- for every Haar measure `μZ` on the centre `Z = Subgroup.center G` (with the σ-algebra
  induced from `G`), every `γ : G` with `JacquetLanglands.IsRegularElliptic γ`, every Haar
  measure `μγ` on `glCentralizer γ` that is right invariant, every `νγ` with
  `QuotientIntegration.IsCompatible (glCentralizer γ) μ μγ νγ`, and every `θ : ℂ` with
  `JacquetLanglands.HasCharacterValue π hπ γ θ`, there is a real `c > 0` with

  `∫ z, χ(z) · orbitalIntegral γ νγ (fun x => f (z * x)) ∂μZ = c * star θ`.

The second clause is the conclusion of `EllipticPseudoCoefficientOrbitalStatement` (module
`Langlands.BaseChange.EllipticPseudoCoefficientOrbitalStatement`) for this one `f`, with the
same binders in the same order; see that module's Markdown for the meaning of the left side
(the orbital integral at `γ` of the central average `f^χ(x) = ∫_Z χ(z) f(z x) dμZ(z)`). The
function `f` is chosen for `μ` alone: one `f` serves for every `μZ`, `γ`, `μγ` and `νγ`, while
`c` may depend on these. The statement does not ask that the orbital integrals of `f` vanish
at the regular semisimple elements that are not elliptic.

## Origin

In the notation of HL, `C^∞_c(G, χ)` is the space of locally constant functions on `G`,
compactly supported modulo `Z`, with `φ(z g) = χ(z)⁻¹ φ(g)`; the traces of its elements and
the orbital integrals `Λ(·, γ)` are taken with one Haar measure `dḡ` on the quotient by `Z`.
For `E = F` and `σ = 1`, the group `N_{E/F}(E×)` of HL is `F× = Z`, and the intertwining
operator of a σ-representation is a scalar, which we take to be the identity. The character
`χ` is unitary, because `IsSquareIntegrable π` includes a unitary central character.

- Existence. HL II.5.13, Proposition, gives a pseudo-coefficient of every discrete series `π`
  in the sense of II.5.13, Définition: a function `φ ∈ C^∞_c(G, χ)` whose trace is `1` at
  `π` and `0` at every other tempered irreducible representation with central character `χ`.
  The proof constructs it as the central average `φ = φ̃^χ` of a function
  `φ̃ ∈ C^∞_c(G)` (printed p. 114).
- Ellipticity. HL II.5.14, Proposition 2 (2), shows that the orbital integrals of a
  pseudo-coefficient `φ` vanish at the regular non-elliptic elements. Its proof (printed
  pp. 115–117; part (2) on pp. 116–117) reduces to the function `φ̃^χ` of II.5.13 by
  II.5.14, Proposition 1. For part (2) it argues by contradiction: it descends a nonzero
  orbital integral to a proper Levi subgroup, obtains there by Proposition 1 (2) a tempered
  representation with nonzero trace, and descends the trace of the induced representation,
  which contradicts part (1). HL obtain Proposition 1 (2) by a global argument.
- Orbital integrals. For such an elliptic `φ`, the simple local trace formula HL II.4.10,
  Lemme 1, gives `Λ(φ, γ) = Σ_{π'} Θ_{π'}(φ) · conj(Θ_{π'}(γ)) = conj(Θ_π(γ))` at every
  regular elliptic `γ`, the sum running over the discrete series `π'` with central character
  `χ`, where `Λ(φ, γ) = ∫_{Z\G} φ(g⁻¹ γ g) dḡ`: every discrete series is tempered, so only
  `π' ≅ π` contributes, with `Θ_π(φ) = 1`.

Kazhdan's Theorem K is the compact-centre analogue: part (a) gives the pseudo-coefficient
`h_π` with vanishing non-elliptic orbital integrals, and part (b) its orbital integrals at the
regular elliptic elements. As printed, part (b) has no complex conjugate; the statement
follows HL's convention, with the conjugate (see the Markdown of
`EllipticPseudoCoefficientOrbitalStatement`).

To pass from `φ` to the statement, fix a Haar measure `μZ₀` on `Z`, let `dḡ₀` be the quotient
of `μ` by `μZ₀` on `Z\G`, let `φ` be a pseudo-coefficient of `π` relative to `dḡ₀` that is
elliptic (as above), and put `f = h φ`, where `h ∈ C^∞_c(G)` satisfies
`∫_Z h(z x) dμZ₀(z) = 1` for every `x` in the support of `φ`. Such an `h` exists because that
support is compact modulo `Z`. Choose a compact open `C ⊂ G` with `Z C` containing it, and
let `a(x) = ∫_Z 1_C(z x) dμZ₀(z)`. The function `a` is locally constant, constant on the
cosets `Z x`, and positive exactly on `Z C`; it vanishes off `Z C`. Put `h(x) = 1 / a(x)`
for `x ∈ C` and `h(x) = 0` for `x ∉ C`. Then `h ∈ C^∞_c(G)`, and for `x ∈ Z C`,
`∫_Z h(z x) dμZ₀(z) = ∫_Z 1_C(z x) dμZ₀(z) / a(x) = 1`. So `f = h φ ∈ C^∞_c(G)`, and its
central average for `μZ₀` is `φ`, because `φ(z x) = χ(z)⁻¹ φ(x)`. In HL's construction `φ`
is itself the central average of `φ̃ ∈ C^∞_c(G)`, so `φ̃`, with the Haar measures on `G` and
`Z` normalized to match `μ` and `μZ₀`, serves as well.

- Traces. Let `μZ` be any Haar measure on `Z` and `dḡ` the quotient of `μ` by `μZ`. For a
  representation `π'` with central character `χ`, `π'(z g) = χ(z) π'(g)`, so
  `∫_{Z\G} f^χ(g) π'(g) dḡ = ∫_G f(g) π'(g) dμ(g)`: the trace of `π'` at `f^χ` relative to
  `dḡ` is its trace at `f` relative to `μ`. Taking `μZ = μZ₀`, the traces of `f` relative to
  `μ` are those of `φ` relative to `dḡ₀`. Every representation tested in
  `IsPseudoCoefficient μ χ π hπ f` (irreducible, admissible, tempered, with central character
  `χ` and not isomorphic to `π`) is one tested in HL II.5.13, Définition, and `π` has central
  character `χ`; so `f` satisfies `IsPseudoCoefficient μ χ π hπ f`.
- The identity. Let `μZ = t μZ₀` with `t > 0`. Then `f^χ = t φ` is elliptic and lies in
  `C^∞_c(G, χ)`, and by the trace identity it is a pseudo-coefficient of `π` relative to
  `dḡ`. Lemme 1, with `dḡ`, gives `Λ(f^χ, γ) = conj(Θ_π(γ)) = star θ` at every regular
  elliptic `γ`, where `θ` is the value of the character of `π` at `γ`. The Markdown of
  `EllipticPseudoCoefficientOrbitalStatement` computes, by Fubini and integration in stages
  over `Z\G_γ`, that for a regular elliptic `γ` the left side of the identity is
  `vol(Z\G_γ)⁻¹ · Λ(f^χ, γ)`, with the volume taken for the quotient of `μγ` by `μZ`; hence
  the identity holds with `c = vol(Z\G_γ)⁻¹ > 0`.

## Relation to other statements

- `PseudoCoefficientExistenceStatement` (module
  `Langlands.BaseChange.PseudoCoefficientExistenceStatement`) asserts the first clause alone,
  for every `n`. This statement is restricted to `0 < n` and adds the identity at the regular
  elliptic elements.
- `EllipticPseudoCoefficientOrbitalStatement` asserts the identity for every pseudo-coefficient
  `f'` with `OrbitalIntegralsVanishOffElliptic μ ⇑f'`. Every irreducible admissible
  representation of `G` has countable dimension and so has a model on a carrier in
  `Type uV`; hence, by the trace identity above, the central average of a pseudo-coefficient
  in the sense of `IsPseudoCoefficient` is a pseudo-coefficient in the sense of HL II.5.13,
  Définition. Two such central averages have the same orbital integrals at every regular
  semisimple element (HL II.5.14, Corollaire 1, printed p. 115, which rests on
  Proposition 1 (2)), so two pseudo-coefficients of `π` have the same `χ`-weighted central
  averages of orbital integrals. The identity for the one `f` of this statement therefore
  holds, with the same `c`, for every pseudo-coefficient of `π` relative to `μ`, and this
  statement implies `EllipticPseudoCoefficientOrbitalStatement`.

## Conventions

The definitions are used under their published names: `IsPseudoCoefficient` and
`HasCentralCharacterRep` (module `Langlands.BaseChange.PseudoCoefficient`),
`JacquetLanglands.IsSquareIntegrable` (module
`Langlands.JacquetLanglands.EssentiallySquareIntegrable`),
`JacquetLanglands.HasCharacterValue` (module `Langlands.JacquetLanglands.LocalCharacter`),
`JacquetLanglands.IsRegularElliptic` (module `Langlands.JacquetLanglands.RegularElliptic`),
`glCentralizer`, `leftQuotientMeasurableSpace` and `leftQuotient_borelSpace` (module
`Langlands.BaseChange.OrbitalIntegral`), `orbitalIntegral` (module
`Langlands.TraceFormula.TwistedOrbital`) and `QuotientIntegration.IsCompatible` (module
`Langlands.Analysis.Local.QuotientMeasure`). The measure `μZ` lives on the subtype
`Subgroup.center G` with its subspace topology and induced σ-algebra. The binders and local
instances are those of `EllipticPseudoCoefficientOrbitalStatement`.

## Sources

- Guy Henniart and Bertrand Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011). Retained source
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0` (PDF page = printed
  page + 8). II.4.10 and Lemme 1 (printed p. 93): elliptic functions, the normalization of
  `Λ(·, γ)`, and the simple local trace formula with the complex conjugate on `Θ_π(γ)`;
  II.5.13, Définition and Proposition (printed pp. 113–114): pseudo-coefficients in
  `C^∞_c(G, χ)` and their existence for the discrete series, constructed as `φ̃^χ` with
  `φ̃ ∈ C^∞_c(G)`; II.5.14, Proposition 1 and Corollaire 1 (printed pp. 114–115): density
  with a fixed unitary central character, and equality of the orbital integrals of two
  pseudo-coefficients; II.5.14, Proposition 2 (2) (statement printed p. 115; proof of
  Proposition 2 pp. 115–117, of part (2) pp. 116–117): pseudo-coefficients are elliptic.
- David Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse Math. 47 (1986), 1–36.
  Source `kazhdan-1986-cuspidal-geometry`, SHA-256
  `06821a391bee5ae07e42cd1c5dfacb0a040f1e6bf0a636c88401309a35b3a886` (PDF page = printed
  page). Theorem K (printed p. 7): pseudo-coefficients of square-integrable representations
  and their orbital integrals at the regular elliptic elements, for a group with compact
  centre.
