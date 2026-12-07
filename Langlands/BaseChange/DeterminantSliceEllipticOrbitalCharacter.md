# The simple local trace formula for pseudo-coefficients normalized on determinant slices

Module `Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacter`, namespace
`Langlands.BaseChange`.

## Main result

`determinantSliceEllipticOrbitalCharacter :
DeterminantSliceEllipticOrbitalCharacterStatement.{u, uV}`.

The statement (module `Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterStatement`,
whose Markdown gives the exact hypotheses) says the following. Let `F` be a nonarchimedean local
field of characteristic zero, `0 < n`, and `G = GL_n(F)` with its Borel σ-algebra. Let `π` be an
irreducible admissible square-integrable representation of `G` on a complex vector space in
`Type uV`, with central character `χ`, let `μ` be a Haar measure on `G`, and let
`f : SchwartzBruhat G` satisfy clauses (a), (b) and (n) of
`DeterminantSlicePseudoCoefficientExistenceStatement`:

- (a) `f` is a pseudo-coefficient of `π` (`IsPseudoCoefficient μ χ π hπ f`);
- (b) the distribution character of every properly induced representation
  `Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))`, for a block shape `B`
  with at least two blocks and an irreducible admissible `Ξ` of `B.Levi F` on a carrier in
  `Type uV`, vanishes at `f`;
- (n) `f` is normalized on determinant slices (`IsDeterminantSliceNormalized χ ⇑f`).

Then for every regular elliptic `γ` with `|det γ| = 1` (`determinantNorm F n γ = 1`), every
right-invariant Haar measure `μγ` on the centralizer `G_γ`, every measure `νγ` on `G_γ \ G`
compatible with `μ` and `μγ`, and every value `θ` of the character of `π` at `γ`, there is a real
`c > 0` with

`orbitalIntegral γ νγ ⇑f = c * star θ`.

This is the simple local trace formula of Henniart–Lemaire 2011, II.4.10, Lemme 1, for a
pseudo-coefficient, which is elliptic by II.5.14, Proposition 2, transported from functions in
`C^∞_c(G, ω)` to a compactly supported function normalized on determinant slices.

## Proof

The proof is one application:

`determinantSliceEllipticOrbitalCharacter_reduction properInducedVanishingOrbital.{u, u, uV}
ellipticPseudoCoefficientOrbital.{u, uV}`.

- `determinantSliceEllipticOrbitalCharacter_reduction` (module
  `Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterReduction`) proves the
  implication
  `ProperInducedVanishingOrbitalStatement.{u, u, uV} →
  EllipticPseudoCoefficientOrbitalStatement.{u, uV} →
  DeterminantSliceEllipticOrbitalCharacterStatement.{u, uV}`.
  It obtains the ellipticity of `f` from clause (b) and the first premise at `E = F`, `σ = 1`;
  applies the second premise with a Haar measure `μZ` on the centre `Z`, which gives
  `∫ z, χ(z) * orbitalIntegral γ νγ (fun x => f (z * x)) ∂μZ = c * star θ` with `c > 0`; shows
  with clause (n) that the integrand is the indicator of the compact open set
  `Z₀ = {z ∈ Z : |det z| = 1}` (`centralDeterminantKernel F n`) times `orbitalIntegral γ νγ ⇑f`; and concludes with the constant
  `c / μZ(Z₀) > 0`.
- `properInducedVanishingOrbital` (module `Langlands.BaseChange.ProperInducedVanishingOrbital`)
  proves `ProperInducedVanishingOrbitalStatement.{u, v, uW}`, here at `v = u` and `uW = uV`: a
  test function whose twisted traces vanish on the irreducible representations properly induced
  from σ-stable irreducible admissible Levi data has σ-orbital integrals vanishing off the
  σ-elliptic set (Henniart–Lemaire 2011, II.5.14, Proposition 2 (2); Arthur–Clozel 1989,
  Chapter 1, Lemma 2.12 (ii)).
- `ellipticPseudoCoefficientOrbital` (module
  `Langlands.BaseChange.EllipticPseudoCoefficientOrbital`) proves
  `EllipticPseudoCoefficientOrbitalStatement.{u, uV}`: for a pseudo-coefficient of `π` whose
  orbital integrals vanish off the elliptic set, the `χ`-weighted central average of its orbital
  integrals at a regular elliptic `γ` is `c * star θ` with `c > 0` (Henniart–Lemaire 2011,
  II.4.10, Lemme 1; Kazhdan 1986, Theorem K(b)).

## References

- G. Henniart, B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011), II.4.10, Lemme 1 (printed p. 93);
  II.5.13, Définition (printed p. 113); II.5.14, Proposition 2 (printed p. 115).
- J. Arthur, L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Ann. of Math. Stud. 120 (1989), Chapter 1, Lemma 2.12.
- D. Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse Math. 47 (1986), Theorem K.
