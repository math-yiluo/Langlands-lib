# The simple local trace formula on determinant slices: a reduction

Module `Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterReduction`. It defines the
`Prop`-valued
`Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterReductionStatement.{u, uV}` and
proves it as `Langlands.BaseChange.determinantSliceEllipticOrbitalCharacter_reduction`.

Sources: Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mém. SMF 124 (2011), cited as HL, for `E = F` and `σ = 1`:
II.4.10, Lemme 1 (printed p. 93), and II.5.14, Proposition 2 (printed p. 115).

## The statement

`DeterminantSliceEllipticOrbitalCharacterReductionStatement.{u, uV}` is the implication

  `ProperInducedVanishingOrbitalStatement.{u, u, uV} →`
  `EllipticPseudoCoefficientOrbitalStatement.{u, uV} →`
  `DeterminantSliceEllipticOrbitalCharacterStatement.{u, uV}`.

The three propositions are defined, and not proved, in the modules of the same names
(`Langlands.BaseChange.ProperInducedVanishingOrbitalStatement`,
`Langlands.BaseChange.EllipticPseudoCoefficientOrbitalStatement` and
`Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterStatement`). In words, for a
nonarchimedean local field `F` of characteristic zero, `0 < n` and `G = GL_n(F)`:

- the first premise (the descent argument in the proof of HL II.5.14, Proposition 2 (2),
  printed pp. 116–117, and of Arthur–Clozel 1989, Chapter 1, Lemma 2.12 (ii), stated for any
  compactly supported test function; see its Markdown) says that a test function whose
  twisted traces vanish on the irreducible representations properly induced from σ-stable
  irreducible admissible Levi data has σ-orbital integrals vanishing off the σ-elliptic set;
  it is used at `E = F`, `σ = 1`,
  `l = 1`, through `orbitalIntegralsVanishOffElliptic_of_properInducedVanishing` (module
  `Langlands.BaseChange.ProperInducedVanishingOrbitalUntwisted`);
- the second premise (HL II.4.10, Lemme 1, applied to a central average) says that for a
  pseudo-coefficient `f` of an irreducible square-integrable `π` with central character `χ`
  whose orbital integrals vanish off the elliptic set, and a Haar measure `μZ` on the centre
  `Z`, the average `∫_Z χ(z) O_γ(f(z ·)) dμZ(z)` at a regular elliptic `γ` is `c · conj θ` with
  `c > 0`, for every character value `θ` of `π` at `γ`;
- the conclusion says that for `f` with the clauses (a), (b) and (n) of
  `DeterminantSlicePseudoCoefficientExistenceStatement` and a regular elliptic `γ` with
  `|det γ| = 1`, the orbital integral `O_γ(f)` itself is `c' · conj θ` with `c' > 0`.

The field universe `u` and the carrier universe `uV` are those of the conclusion; the first
premise is used with `E = F`, so its two field universes are both `u`, and its Levi carriers
are in `uV`, where clause (b) quantifies.

## The proof

`determinantSliceEllipticOrbitalCharacter_reduction` takes the premises `hP` and `hK` and
introduces the data of the conclusion: `F`, `n`, `0 < n`, the local Borel σ-algebra and the
topological instances on `G`, `V`, `π`, `hπ`, irreducibility, square-integrability, `χ`, the
central character, the Haar measure `μ`, `f`, the clauses (a), (b), (n), `γ` with
`IsRegularElliptic γ` and `determinantNorm F n γ = 1`, `μγ`, `νγ` with `IsCompatible` and `θ`
with `HasCharacterValue π hπ γ θ`.

1. *Ellipticity.* `orbitalIntegralsVanishOffElliptic_of_properInducedVanishing` applied to
   `hP` and to clause (b), whose conclusion holds in particular when the induced
   representation is irreducible, gives `OrbitalIntegralsVanishOffElliptic μ ⇑f`.
2. *A Haar measure on the centre.* The centre is closed in `G` (it is the centralizer of
   `Set.univ`, closed by `Set.isClosed_centralizer`), hence locally compact, and `μZ` is
   `Measure.haar` on it.
3. *The premise `hK`* applied to clause (a), step 1, `μZ`, `γ`, `μγ`, `νγ` and `θ` gives
   `c > 0` with `∫ z, χ(z) * orbitalIntegral γ νγ (fun x => f (z * x)) ∂μZ = c * star θ`.
4. *The integrand.* Let `Z₀ = centralDeterminantKernel F n = {z ∈ Z : |det z| = 1}`.
   `centralCharacter_mul_orbitalIntegral_translate` shows that for every central `z` the
   integrand is the indicator of `Z₀` times `O_γ(f)`:
   - if `|det z| = 1`, clause (n1) gives `f(z x) = χ(z)⁻¹ f(x)` for all `x`, so by
     homogeneity of the orbital integral (`orbitalIntegral_const_mul`) the integrand is
     `χ(z) χ(z)⁻¹ O_γ(f) = O_γ(f)`;
   - if `|det z| ≠ 1`, the descended integrand vanishes at every coset `G_γ x`: if
     `f(z x⁻¹ γ x) ≠ 0`, clause (n2), applied to the central element `z⁻¹` and to
     `z x⁻¹ γ x`, whose translate `x⁻¹ γ x` has `|det| = |det γ| = 1`, gives
     `|det (z x⁻¹ γ x)| = 1`, that is `|det z| = 1`.
5. *The integral.* `Z₀` is open (`isOpen_centralDeterminantKernel`, as a fibre of the locally
   constant `|det|`), so `integral_indicator_const` turns the left side of step 3 into
   `μZ(Z₀) · O_γ(f)`, with `μZ(Z₀)` read as a real number. `Z₀` is nonempty (it contains `1`),
   so `μZ(Z₀) > 0`; it is compact (`isCompact_centralDeterminantKernel`, below), so
   `μZ(Z₀) < ∞`.
6. *Conclusion.* `c' = c / μZ(Z₀) > 0` and `O_γ(f) = c' · star θ`.

`isCompact_centralDeterminantKernel` (for `0 < n`): every central element is a scalar
`a · 1` (`exists_scalar_of_mem_center`), and `|det (a · 1)| = |a|ⁿ`
(`determinantNorm_scalar`). If this is `1`, then `|a| = 1` because `n ≠ 0`
(`pow_eq_one_iff_of_nonneg`), so `a` lies in the unit group of the valuation ring
(`Plancherel.fieldNormUnits_ker`). Hence `Z₀` is a closed subset
(`isClosed_centralDeterminantKernel`) of the image of the compact unit group
(`isCompact_unitGroup`) under the continuous map `a ↦ a · 1` into the centre.

## Provenance

The conclusion is HL II.4.10, Lemme 1, for a pseudo-coefficient, which is elliptic by HL
II.5.14, Proposition 2, transported to a compactly supported function normalized on
determinant slices, as the Markdown of `DeterminantSliceEllipticOrbitalCharacterStatement`
explains. The first premise supplies the ellipticity, the second the simple local trace
formula for the central average; the module proves the remaining step, the comparison of the
central average with the orbital integral on `G¹ = {|det| = 1}`.

## Sources

- Guy Henniart and Bertrand Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011). Retained source
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0` (PDF page = printed
  page + 8). II.4.10 and Lemme 1 (printed p. 93); II.5.14, Proposition 2 (printed p. 115).
