# Discrete Hecke isolation of a cuspidal representation of `GL_n`

Module `Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationProof`, namespace
`Langlands.Automorphic.DiscreteHeckeIsolation`. It proves
[`GeneralLinearDiscreteCuspidalHeckeIsolationStatement`](GeneralLinearDiscreteCuspidalHeckeIsolationStatement.md)
as the theorem `generalLinearDiscreteCuspidalHeckeIsolation`. The statement has no universe
parameters; the classes, presentations and spectral systems of the proof live at universe
level `0`.

In words: let `S` be a cuspidal realization of `GL_{r+1}` over a number field `F` with compact
adele quotient, trivial on the positive split centre, and let `P` be an irreducible closed
invariant subspace of the canonical `L²([GL_{r+1}])`. If at every finite place `p` outside a
finite set `E` some spherical Hecke character `χ` is carried both by `P` and by all of `S`, then
every form of `S` has an `L²` class and `P = cuspidalRealizationClosure F r S`.

## Results

- `generalLinearDiscreteCuspidalHeckeIsolation_of_recovery`. The conclusion of the statement,
  assuming `Unramified.CuspidalEulerConstituentRecoveryStatement.{0, 0}` (Euler-polynomial
  constituent recovery for families of cuspidal classes).
- `generalLinearDiscreteCuspidalHeckeIsolation : GeneralLinearDiscreteCuspidalHeckeIsolationStatement`.

## Implemented proof

**Recovery.** `Unramified.cuspidalSpectralRigidityLandauReduction` derives
`Unramified.CuspidalSpectralRigidityStatement` from absolute convergence of the partial
Rankin–Selberg Euler products of cuspidal pairs and from the poles of the completed pair
L-functions. The first is the theorem `Langlands.Global.cuspidalPairAbsoluteConvergence`, the
second the theorem `Langlands.Global.CuspidalPairPoles.cuspidalPairPole`. The third conjunct of
the rigidity statement is `CuspidalEulerConstituentRecoveryStatement`; the main theorem applies
`generalLinearDiscreteCuspidalHeckeIsolation_of_recovery` to it, at universe levels `0, 0`.

**Isolation from recovery.** Fix `F`, `r`, `S`, `P`, `E` as in the statement and specialize
recovery to `F` (`TraceFormula.HeckeIsolation.recoveryAt_of_statement`).

1. *Classes of the forms.* `generalLinearCanonicalCuspidalFormClass` gives every form of `S` an
   `L²` class, using that `S` is trivial on the positive split centre. This is the first
   conclusion.
2. *Presentation of `S`.* `exists_cuspidalSpectralPresentation` (module
   [`GeneralLinearDiscreteCuspidalHeckeIsolationReduction`](GeneralLinearDiscreteCuspidalHeckeIsolationReduction.md))
   gives a cuspidal spectral presentation `A` of `S`; by `hasSpectralSystem_ofFixedRank` its
   system is attached to the full cuspidal class of `S`.
3. *`P` is cuspidal.* Suppose `P` is not contained in the canonical full cuspidal subspace.
   `generalLinearResidualHeckeCharacter` (module
   [`GeneralLinearResidualHeckeCharacterProof`](GeneralLinearResidualHeckeCharacterProof.md))
   gives `m > 1` cuspidal classes `c j` with attached systems `t j`, and a system `s` with the
   Euler polynomials of the sum of the `t j` off a finite set, such that outside the exceptional
   set of `s` every spherical Hecke character carried by `P` has the standard Hecke scalars of
   `s`. At each place `p` outside `E` and the exceptional sets of `A` and `s`, take the common
   character `χ` of the hypothesis. On all of `S` it has the standard scalars of `A`
   (`standardHeckeScalar_of_realization_character`); on `P` it has those of `s`. The standard
   scalars determine the Euler polynomial (`Unramified.eq_of_standardHeckeScalar_eq`), so the
   system of `A` and `s` have the same Euler polynomials off a finite set. Recovery excludes this:
   `TraceFormula.HeckeIsolation.not_sameEulerPolynomials_of_card_ne_one` says the Hecke family of
   a single cuspidal class is not that of an attached family with a number of constituents other
   than one.
4. *Identification.* With `P` in the canonical cuspidal subspace,
   `eq_cuspidalRealizationClosure_of_le_cusp` (module
   [`GeneralLinearDiscreteCuspidalHeckeIsolationReduction`](GeneralLinearDiscreteCuspidalHeckeIsolationReduction.md))
   gives `P = cuspidalRealizationClosure F r S`. That lemma realizes `P` by a cuspidal
   realization `R`, compares Euler polynomials of `S` and `R` through the common characters,
   applies singleton recovery and cuspidal operator multiplicity one to get `R = S`, and
   identifies the closure of the classes of the forms of `S` with `P`.

The proof does not use the classification of the residual spectrum: for a noncuspidal summand it
uses only that its spherical Hecke characters are those of a sum of at least two cuspidal
families, which `generalLinearResidualHeckeCharacter` obtains from Langlands's cuspidal support
theorem.

## Mathematical source

- Constituent recovery: H. Jacquet and J. Shalika, *On Euler products and the classification of
  automorphic forms II*, Amer. J. Math. 103 (1981), Theorem (4.4) and its proof, p. 809 (PDF
  p. 34), source ID `jacquet-shalika-1981-euler-ii`; its inputs are the absolute convergence of
  Jacquet–Shalika I, Theorem (5.3), p. 555 (PDF p. 57), source ID
  `provided-6d5abbbab517cf7269b6ab243e0d7a101940980b658f88cb722e13748f802ad4`, and the poles of
  J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations* (2024),
  Theorem 11.7.1, p. 309 (PDF p. 320), source ID `getz-hahn-2024-automorphic-representations`.
- Noncuspidal summands: R. P. Langlands, *On the notion of an automorphic representation. A
  supplement to the preceding paper*, Proc. Sympos. Pure Math. 33, part 1 (1979), 203–207,
  Proposition 2 and its proof, pp. 204–205 (PDF pp. 199–200), source ID
  `langlands-1979-notion-automorphic-representation`.
- Cuspidal multiplicity one: Getz–Hahn, Theorem 11.4.3, p. 303 (PDF p. 314). Strong
  multiplicity one in the form used here is Getz–Hahn, Theorem 11.7.2, p. 309 (PDF p. 320).
