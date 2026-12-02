# Proof of the closed-pushforward input of the Frobenius sequence

Module `Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceClosedPushforwardProof`,
namespace `Langlands.Henniart.Laumon`. It proves
`CondensedFrobeniusSequenceClosedPushforwardStatement`
(`Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequenceInputs`).

## Results

- `preservesFiniteColimits_lowerStar_of_noetherianSpace`: for a scheme \(Y\) with noetherian
  underlying space, a closed immersion \(i : Z \to Y\) and a commutative condensed ring
  \(\Lambda\), the pushforward \(i_*\) of module objects preserves finite colimits. *Proof.* The
  complement \(U\) of the image of \(i\) is open, and its inclusion is quasi-compact because
  every subset of a noetherian space is compact. weil-conjectures'
  `CondensedRing.preservesFiniteColimits_lowerStar_of_isCompl` applies to \(i\) and
  \(U \to Y\).
- `noetherianSpace_geometricFiber`: let \(t : X_0 \to \operatorname{Spec} k\) be locally of
  finite type and quasi-compact, with \(k\) a finite field. Then the geometric fibre
  \(X_0 \times_k \bar k\) has noetherian underlying space. *Proof.* Its structure morphism to
  \(\operatorname{Spec} \bar k\) is a base change of \(t\), hence locally of finite type and
  quasi-compact. So the fibre is locally noetherian and quasi-compact over the noetherian
  \(\operatorname{Spec} \bar k\).
- `condensedFrobeniusSequenceClosedPushforward : CondensedFrobeniusSequenceClosedPushforwardStatement`.
  *Proof.* For `X` as in the statement, `X.left` is noetherian. Its geometric fibre has
  noetherian underlying space by the previous lemma. So \(i_*\) and the pushforward along
  \(\bar\imath : \overline Z \to \overline X\) preserve finite colimits, and
  `frobeniusSequence_lowerStar_of_isClosedImmersion`
  (`Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceClosedPushforward`), taken at
  \(\Lambda = \) `Profinite.padicAlgClRingObj ℓ`, gives the conclusion. The hypothesis that
  \(N\) is constructible is not used.

## Lean form

The module removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`. The declarations of
weil-conjectures used here are those of commit `a25955cde4f85f67bef3149a6efc3efe20c22132`.
