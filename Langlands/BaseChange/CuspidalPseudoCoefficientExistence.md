# Existence of elliptic pseudo-coefficients for the discrete series of `GL_n(F)`

Module `Langlands.BaseChange.CuspidalPseudoCoefficientExistence`, namespace
`Langlands.BaseChange`.

## Main result

`cuspidalPseudoCoefficientExistence : CuspidalPseudoCoefficientExistenceStatement.{u, uV}`.

The statement (module `Langlands.BaseChange.CuspidalPseudoCoefficientExistenceStatement`, whose
Markdown page gives it in full) says the following. Let `F` be a nonarchimedean local field of
characteristic zero, `0 < n`, and `G = GL_n(F)` with its Borel σ-algebra. Let `π` be an
irreducible admissible square-integrable representation of `G` on a complex vector space in
universe `uV`, with central character `χ`, and let `μ` be a Haar measure on `G`. Then there is
one locally constant, compactly supported `f : SchwartzBruhat (GL_n(F))` with

- (a) `IsPseudoCoefficient μ χ π hπ f`: the trace of `f` at `π` is `1`, and at every other
  irreducible admissible tempered representation of central character `χ` (carrier in
  universe `uV`) it is `0`;
- (b) the trace of `f` at every admissible representation unnormalized-induced from an
  irreducible admissible representation (carrier in universe `uV`) of the Levi subgroup of a
  proper standard block parabolic subgroup is `0`;
- (c) `OrbitalIntegralsVanishOffElliptic μ ⇑f`: the orbital integrals of `f` vanish at every
  regular semisimple element that is not regular elliptic;
- (d) a neighbourhood `U` of `1` such that `orbitalIntegral γ νγ ⇑f ≠ 0` for every regular
  elliptic `γ ∈ U` and all compatible measures on the centralizer and the quotient.

Sources: Kazhdan 1986, Theorems J(b) and K (with Theorem A as the compact-support analogue of
J(b)); Henniart–Lemaire 2011, II.5.13, II.5.14, Proposition 2, and II.6.7, for `E = F` and
`σ = 1`.

## Proof

The proof is one application of `cuspidalPseudoCoefficientExistenceReduction` (module
`Langlands.BaseChange.CuspidalPseudoCoefficientExistenceReduction`), which derives the statement
from four statements at the same universe parameters. Each is supplied by a proved theorem:

1. `TwistedTracePaleyWienerStatement.{u, u, uV}`, the twisted trace Paley–Wiener theorem, is
   `twistedTracePaleyWiener` (module `Langlands.BaseChange.TwistedTracePaleyWiener`). At
   `E = F` and `σ = 1` it gives a test function with trace `1` at `π`, trace `0` at the other
   tempered representations of central character `χ`, and trace `0` at the proper inductions.
2. `ProperInducedVanishingOrbitalStatement.{u, u, uV}`, the vanishing off the elliptic set of
   the orbital integrals of a test function whose traces at the properly induced
   representations vanish, is `properInducedVanishingOrbital` (module
   `Langlands.BaseChange.ProperInducedVanishingOrbital`). It gives clause (c).
3. `DeterminantSliceEllipticOrbitalCharacterStatement.{u, uV}`, the simple local trace formula
   for pseudo-coefficients normalized on determinant slices with vanishing properly induced
   traces, is
   `determinantSliceEllipticOrbitalCharacter_reduction properInducedVanishingOrbital
   ellipticPseudoCoefficientOrbital` (module
   `Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterReduction`). Here
   `ellipticPseudoCoefficientOrbital` (module `Langlands.BaseChange.EllipticPseudoCoefficientOrbital`)
   proves `EllipticPseudoCoefficientOrbitalStatement`, the `χ`-weighted central average form of
   the simple local trace formula (Henniart–Lemaire 2011, II.4.10, Lemme 1).
4. `SquareIntegrableCharacterNearIdentityStatement.{u, uV}`, the constancy and nonvanishing of
   the character of a square-integrable representation on the regular elliptic elements near
   `1`, is
   `squareIntegrableCharacterNearIdentityFromTransfer squareIntegrableTransferExistence`
   (modules `Langlands.JacquetLanglands.SquareIntegrableCharacterNearIdentityFromTransfer` and
   `Langlands.JacquetLanglands.SquareIntegrableTransferProof`); the second theorem proves the
   existence of the Jacquet–Langlands transfer of square-integrable representations of
   `GL_n(F)` to the multiplicative group of a central division algebra of dimension `n ^ 2`.

Inside the reduction, a pseudo-coefficient with (a) and (b) from the Paley–Wiener theorem is
replaced by its average over determinant slices, which keeps (a) and (b); item 2 then gives (c)
and items 3 and 4 give (d) through `determinantSliceEllipticNonvanishing_reduction`.

None of the theorems used assumes `CuspidalPseudoCoefficientExistenceStatement` or
`DeterminantSlicePseudoCoefficientExistenceStatement`. The module
`Langlands.BaseChange.DeterminantSlicePseudoCoefficientStatement` is imported only for the
predicate `IsDeterminantSliceNormalized`.

## References

- D. Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse Math. 47 (1986), 1–36,
  Theorems A, J(b) and K.
- G. Henniart, B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011), II.4.10, Lemme 1; II.5.13;
  II.5.14, Proposition 2; II.6.7.
