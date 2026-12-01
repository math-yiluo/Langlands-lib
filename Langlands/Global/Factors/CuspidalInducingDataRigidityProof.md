# Rigidity of cuspidal inducing data from unramified local components: proof

`Langlands.Global.cuspidalInducingDataRigidity` proves
`Langlands.Global.CuspidalInducingDataRigidityStatement.{u, uQ}`, unchanged, with
all of its hypotheses and both universe parameters: `u` for the number field and
every local carrier, and `uQ` for the factor universe of the spectral
presentations.

[Target statement](CuspidalInducingDataRigidityStatement.md)

The statement is Jacquet–Shalika II, Theorem (4.4), in the form of Getz–Hahn,
Theorem 10.7.2. Let `F` be a number field. Let `T i` (`i < k`) and `T' j`
(`j < k'`) be cuspidal realizations of `GL_(m i + 1)` and `GL_(m' j + 1)` over
`F`, with total rank `r + 1` on each side. Take spectral presentations of them
whose finite local components are irreducible and admissible. Suppose that at
every finite place `v` outside a finite set `S`, every local component is
spherical and the two normalized block inductions to `GL_(r+1)(F_v)` have a
common spherical subquotient. Then a bijection `e : Fin k ≃ Fin k'` matches the
full positive-rank cuspidal classes: `⟨m i, (T i).isoClass⟩ =
⟨m' (e i), (T' (e i)).isoClass⟩` for every `i`. Repeated classes are matched
with their multiplicities. Nothing is assumed at the infinite places.

## Proof

The Lean proof is one application:

```lean
cuspidalInducingDataRigidity_of_constituentRecovery.{u, uQ}
  Automorphic.Unramified.cuspidalSpectralRigidity.{u, uQ}.2.2
```

It combines two results of the Library.

1. `Langlands.Global.cuspidalInducingDataRigidity_of_constituentRecovery`
   (`Langlands/Global/Factors/CuspidalInducingDataRigidityReduction.lean`)
   proves `CuspidalInducingDataRigidityReductionStatement.{u, uQ}`, the
   implication
   `Automorphic.Unramified.CuspidalEulerConstituentRecoveryStatement.{u, uQ} →
   CuspidalInducingDataRigidityStatement.{u, uQ}`. This is the local part of the
   argument. It forms the full classes `⟨m i, (T i).isoClass⟩` and
   `⟨m' j, (T' j).isoClass⟩` and attaches to them the spectral systems of the
   given presentations (`CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff`).
   Take a finite place outside `S` and outside the exceptional sets of all these
   spectral systems. There `hasSphericalSpectrum_padicObject` identifies each
   block's eigenvalues with a spherical spectrum of its canonical p-adic object.
   `exists_hasSphericalSpectrum_of_isSubquotientOf_productInduced` shows that the
   common spherical subquotient `A` has a spectrum equal to the concatenation of
   the block spectra, on each side separately. `sphericalSpectrumUniqueness`
   identifies the two spectra of `A`. Taking the product of the factors
   `1 - z X` gives equal local Euler polynomials of the two summed spectral
   systems (`SpectralSystem.finiteSum`) at every such place, so the sums satisfy
   `SameEulerPolynomials`.
   [Reduction](CuspidalInducingDataRigidityReduction.md)
2. `Langlands.Automorphic.Unramified.cuspidalSpectralRigidity`
   (`Langlands/Automorphic/Unramified/CuspidalSpectralRigidityProof.lean`)
   proves `CuspidalSpectralRigidityStatement.{uF, uV}` for all universes. Its
   third conjunct, selected by `.2.2`, is
   `CuspidalEulerConstituentRecoveryStatement.{uF, uV}`. Take two finite lists
   of full positive-rank cuspidal classes, possibly with repetitions, and
   spectral systems attached to them. If the summed systems have the same Euler
   polynomials outside a finite set, then a bijection of the index types matches
   the lists. Its proof derives this from linear independence of the power
   traces of distinct cuspidal classes (Jacquet–Shalika II, Theorem (4.2)). That
   independence comes from absolute convergence of cuspidal pair Euler
   products, the pole profile of cuspidal pair L-functions and Landau's
   positivity argument.
   [Cuspidal spectral rigidity](../../Automorphic/Unramified/CuspidalSpectralRigidityProof.md)

The proof instantiates both results at the target's universes, `uF := u` and
`uV := uQ`. The premise of the reduction is then exactly the selected conjunct,
and the conclusion is the target.

## Route and provenance

The proof follows Jacquet–Shalika's route for Theorem (4.4) (JS II, p. 809).
First, the Satake class of the unramified component of the induced
representation is the sum of the Satake classes of the blocks, so the
hypothesis gives the equality of these sums, their display (1). This is the
reduction. Second, the resulting equality of unramified
spectra recovers the two lists of cuspidal representations up to a permutation,
by the linear independence of Theorem (4.2) (displays (2)–(4) and the closing
argument). This is the recovery conjunct of `cuspidalSpectralRigidity`. There
is one difference of form. Jacquet–Shalika compare power traces. The reduction
compares Euler polynomials, and `cuspidalSpectralRigidity` converts these back
to power traces before applying independence. Getz–Hahn state the theorem as
Theorem 10.7.2 and cite Jacquet–Shalika's Theorem 4.4 for it. The statement
page explains how its hypotheses and conclusion match both sources.

- H. Jacquet and J. Shalika, *On Euler Products and the Classification of
  Automorphic Forms II*, Amer. J. Math. **103** (1981), 777–815: Theorem (4.4)
  and its proof, printed p. 809 (PDF p. 34); Theorem (4.2) and its proof,
  printed pp. 806–807 (PDF pp. 31–32). Registered source
  `jacquet-shalika-1981-euler-ii`, SHA-256
  `4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`. The
  registered file has no text layer, and the printed page is the PDF page plus
  775.
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*,
  Graduate Texts in Mathematics 300, Springer (2024): Theorem 10.7.2, printed
  p. 287 (PDF p. 299). Registered source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.

## Checks

The module compiles with no errors and no warnings. The theorem has universe
parameters `u` and `uQ`. It depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.
