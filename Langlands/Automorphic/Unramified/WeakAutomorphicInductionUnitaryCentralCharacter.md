# Unitary central characters of weak automorphic inductions of unitary Hecke characters

`Langlands.Automorphic.Unramified.hasUnitaryCentralCharacter_of_isWeakAutomorphicInductionOf`
proves: let `E/F` be an extension of number fields, with `AdeleQuotient F` compact, `S` a
cuspidal realization of rank `r + 1` over `F`, and `ξ` a unitary Hecke character of `E`. If the
class `S.isoClass` is a weak automorphic induction of `ξ`
(`IsWeakAutomorphicInductionOf.{uF, uE, uV} ξ`), then `S` has unitary central character
(`RelativeWeilGroup.HasUnitaryCentralCharacter S`).

The field universes `uF`, `uE` and the presentation universe `uV` are independent.

## Proof

The proof follows the proof of `weakInductionUnitaryCentralCharacter` in the module
`WeakInductionUnitaryCentralCharacter`, which treats a weak induction of a cuspidal
realization rather than of a Hecke character. Its two private lemmas are repeated here as
private lemmas.

- `isUnitary_of_cofinite_uniformizer`: a Hecke character that is unramified at almost every
  finite place, with value of absolute value one at the uniformizer there, is unitary. The
  composite of the character with the complex modulus is trivial at all those places, hence
  globally trivial by `heckeLocalComponentRigidity`.
- `norm_leadingCoeff_eulerPolynomial`: outside the exceptional set of a spectral presentation
  of `S`, the absolute value of the leading coefficient of the Euler polynomial equals that of
  the central character of `S` at the uniformizer
  (`finiteUniformizerValue_eq_elementaryCoefficient`).

Choose the central character `ω` of `S` by irreducibility and a presentation `P` of `S` for
which the Euler identity of the weak automorphic induction holds at almost every place
(`IsoClass.isWeakAutomorphicInductionOf_iff`). At such a place `v` outside the exceptional set
of `P`, where also `ω` is unramified, the Euler polynomial of `P` at `v` is
`WeakInduction.inducedEulerPolynomial`, the product over the places `w` of `E` above `v` of
`1 − ξ_w(ϖ_w) X^{f_w}` with `f_w > 0` the residue degree. The leading coefficient of each
factor is `−ξ_w(ϖ_w)`, of absolute value one since `ξ` is unitary. Hence `ω` has value of
absolute value one at the uniformizer of almost every place, and the first lemma makes it
unitary.

## Source

The Euler-product comparison is the definition of weak automorphic induction used in
Henniart 2012, *Induction automorphe globale pour les corps de nombres*, §1.1, printed p. 2,
as recorded for the Library's analogue in `WeakInductionUnitaryCentralCharacter`.
