# Existence of pseudo-coefficients normalized on determinant slices

Module `Langlands.BaseChange.DeterminantSlicePseudoCoefficientExistence`, namespace
`Langlands.BaseChange`.

## Main result

`determinantSlicePseudoCoefficientExistence :
DeterminantSlicePseudoCoefficientExistenceStatement.{u, uV}`.

The statement is defined in the module
`Langlands.BaseChange.DeterminantSlicePseudoCoefficientStatement`, and its Markdown gives the
exact hypotheses. In words: let `F` be a nonarchimedean local field of characteristic zero,
`0 < n`, and `G = GL_n(F)` with its Borel σ-algebra. Let `π` be an irreducible admissible
square-integrable representation of `G` on a complex vector space in `Type uV`, with central
character `χ`, and let `μ` be a Haar measure on `G`. Then there is a locally constant, compactly
supported `f : SchwartzBruhat G` with the following properties:

- (a) `f` is a pseudo-coefficient of `π` (`IsPseudoCoefficient μ χ π hπ f`). The trace of `π`
  at `f` is `1`. The trace at every irreducible admissible tempered representation of central
  character `χ`, with carrier in `Type uV` and not isomorphic to `π`, is `0`.
- (b) Take a block shape `B` with at least two blocks, an irreducible admissible
  representation `Ξ` of `B.Levi F` on a carrier in `Type uV`, and a proof `h` that the
  unnormalized smooth induction
  `Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))` is admissible. Then
  the character of this induction, formed with `h`, vanishes at `f`. The statement quantifies
  over every such `B`, `Ξ` and `h`.
- (n) `f` is normalized on determinant slices (`IsDeterminantSliceNormalized χ ⇑f`):
  - the central elements `z` with `|det z| = 1` act on `f` by `χ(z)⁻¹`;
  - on `Z · G¹`, `f` vanishes outside `G¹ = {g : |det g| = 1}`.
- (d) There is a neighbourhood `U` of `1` with the following property. Take a regular elliptic
  `γ ∈ U`, a right Haar measure `μγ` on the centralizer of `γ`, and a quotient measure `νγ`
  compatible with `μ` and `μγ`. Then the orbital integral `orbitalIntegral γ νγ ⇑f` is nonzero.

Henniart–Lemaire 2011, II.5.13 (Proposition and Remarque) and II.5.14 (Proposition 2), for
`E = F` and `σ = 1`, construct pseudo-coefficients with fixed central character `χ` and
vanishing characters at the proper inductions. Their pseudo-coefficients are obtained by
projecting a compactly supported function into `C^∞_c(G, χ)`, the space of functions that
transform under the centre by `χ⁻¹` and are compactly supported modulo the centre. Kazhdan's
Theorem K (1986, printed p. 7) is the analogous result for a group with compact centre, which
Kazhdan assumes (printed p. 2). There the witness lies in his space `A(G)` of compactly
supported functions whose orbital integrals vanish on the regular nonelliptic classes. The
centre `Fˣ` of `GL_n(F)` is not compact, so Theorem K does not apply to `G` as stated. The
nonvanishing (d) near the identity follows the argument of Henniart–Lemaire 2011, II.6.7. They
give that argument in the setting of nonzero characteristic fixed in their II.6.1. Here the
character input comes instead from the characteristic-zero Jacquet–Langlands transfer in the
Library (step 5 below).

Here `f` is compactly supported on `G`, and clause (n) is the normalization that lets it play
the role of a function in `C^∞_c(G, χ)`. The Markdown of the statement module explains the
origin and use of this normalization.

## Proof

The proof is one term:

```
determinantSlicePseudoCoefficientReduction cuspidalPseudoCoefficientExistence
  (determinantSliceEllipticNonvanishing_reduction determinantSliceEllipticOrbitalCharacter
    (squareIntegrableCharacterNearIdentityFromTransfer squareIntegrableTransferExistence))
```

It combines two implications and four proved results. All of them are in the Library at the
universes `u` (the field) and `uV` (the carriers). The transfer theorem is used with its
division-algebra carrier universe set to `0`.

1. `determinantSlicePseudoCoefficientReduction` (module
   `Langlands.BaseChange.DeterminantSlicePseudoCoefficientReduction`) proves
   `CuspidalPseudoCoefficientExistenceStatement.{u, uV} →
   DeterminantSliceEllipticNonvanishingStatement.{u, uV} →
   DeterminantSlicePseudoCoefficientExistenceStatement.{u, uV}`.
   The first premise gives a pseudo-coefficient `f₀` with clauses (a) and (b). The reduction
   replaces `f₀` by a finite combination `f` of central translates of cut-offs of `f₀`. This `f`
   keeps (a) and (b) and is normalized on determinant slices (n). The second premise then gives
   clause (d) for `f`.
2. `cuspidalPseudoCoefficientExistence` (module
   `Langlands.BaseChange.CuspidalPseudoCoefficientExistence`) proves
   `CuspidalPseudoCoefficientExistenceStatement.{u, uV}`. This is the existence of a
   pseudo-coefficient with three properties. Its characters vanish at the proper inductions. Its
   orbital integrals vanish at the regular semisimple elements outside the regular elliptic set.
   Its orbital integrals are nonzero at the regular elliptic elements near `1`. Compare the
   construction of Henniart–Lemaire 2011, II.5.13 and II.5.14, with the elliptic argument of
   their II.6.7. Kazhdan 1986, Theorems J(b) and K, is the compact-centre analogue.
3. `determinantSliceEllipticNonvanishing_reduction` (module
   `Langlands.BaseChange.DeterminantSliceEllipticNonvanishingReduction`) proves
   `DeterminantSliceEllipticOrbitalCharacterStatement.{u, uV} →
   JacquetLanglands.SquareIntegrableCharacterNearIdentityStatement.{u, uV} →
   DeterminantSliceEllipticNonvanishingStatement.{u, uV}`.
   Let `f` satisfy (a), (b) and (n). The second premise gives `c ≠ 0` and a neighbourhood `U`
   of `1` such that the character of `π` has the value `c` at every regular elliptic `γ ∈ U`.
   The reduction intersects `U` with the kernel `{g : |det g| = 1}` of the determinant norm.
   That kernel is an open subgroup, so the intersection is again a neighbourhood of `1`. Let `γ`
   be a regular elliptic element of the intersection. Because `|det γ| = 1`, the first premise
   applies and writes the orbital integral of `f` at `γ` as `c' · conj c` with `c' > 0`. So the
   orbital integral is nonzero. Henniart–Lemaire 2011, II.6.7, give the same argument in their
   setting.
4. `determinantSliceEllipticOrbitalCharacter` (module
   `Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacter`) proves
   `DeterminantSliceEllipticOrbitalCharacterStatement.{u, uV}`. This is the simple local trace
   formula for pseudo-coefficients normalized on determinant slices, at the regular elliptic `γ`
   with `|det γ| = 1` (Henniart–Lemaire 2011, II.4.10, Lemme 1, with II.5.14, Proposition 2).
5. `squareIntegrableCharacterNearIdentityFromTransfer` (module
   `Langlands.JacquetLanglands.SquareIntegrableCharacterNearIdentityFromTransfer`) proves
   `JacquetLanglands.SquareIntegrableTransferExistenceStatement.{u, uV, 0} →
   JacquetLanglands.SquareIntegrableCharacterNearIdentityStatement.{u, uV}`.
   `squareIntegrableTransferExistence` (module
   `Langlands.JacquetLanglands.SquareIntegrableTransferProof`) proves its premise: every
   irreducible square-integrable representation of `GL_n(F)` has a Jacquet–Langlands partner on
   `Dˣ`, for a central division algebra `D` of dimension `n ^ 2` over `F`. Together they show
   that the character of each discrete series representation is a nonzero constant on the
   regular elliptic elements of some neighbourhood of `1`. The constancy is asserted only on the
   regular elliptic elements, and that is all step 3 uses.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## References

- D. Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse Math. 47 (1986): standing
  assumption of compact centre (printed p. 2); Theorems J(b) and K (printed pp. 6–7).
- G. Henniart, B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011): II.4.10, Lemme 1 (printed p. 93);
  II.5.13, Proposition and Remarque (printed pp. 113–114); II.5.14, Proposition 2 (printed
  pp. 115–117); II.6.7 (printed pp. 123–124).
