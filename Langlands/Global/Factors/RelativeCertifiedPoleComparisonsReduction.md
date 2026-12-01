# Henniart's Lemme 2.8 for witnessed relative pairs, from Corollaire 2.3

Module `Langlands.Global.Factors.RelativeCertifiedPoleComparisonsReduction`.

This module proves a conditional result: Henniart's Corollaire 2.3, in the form of
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedTemperedFactorStatement`,
implies `Langlands.Global.PoleComparison.RelativeCertifiedPoleComparisonsStatement`.
Corollaire 2.3 is a premise of the two theorems below; the module
`Langlands.Global.Factors.RelativeCertifiedPoleComparisonsProof` supplies it and proves
the statement.

## Provenance

G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
p-adique*, Invent. Math. 139 (2000), 439–455, registered as
`henniart-2000-simple-proof`. Corollaire 2.3 is on printed pp.444–445 (PDF pp.6–7),
Théorème 2.4 and its Corollaire on printed p.445 (PDF p.7), Lemme 2.8 and its proof
on printed pp.447–448 (PDF pp.9–10). In the proof of Lemme 2.8, Henniart applies the
Corollaire of §2.4 to `Π` and to `Π'^∨`, obtains
`L(s, Π_v × Π'^∨_v) = L(s, S_v ⊗ S'^∨_v)`, and compares the orders of the poles at
`s = 0`. Henniart's Corollaire 2.4 is Corollaire 2.3 together with the temperedness of
the local components, which he obtains from Théorème 2.4. For witnessed generators
that temperedness is already part of the data: the local component of a witnessed
generator has a unitary supercuspidal support, so it is equivalent to a normalized
induction of unitarizable supercuspidal representations and is tempered. This module
therefore applies Corollaire 2.3 directly and does not use Théorème 2.4.

The following parts are derived for the finite-relative, witnessed setting of the
statement (they are listed among its proof obligations in the statement Markdown, §5):

- the cuspidal contragredient is the Library's actual one
  (`cuspidalUnitaryContragredientExistence`), with a presentation from
  `cuspidalContragredientPresentationExistence`, the association of the dual Weil
  representation from `presentedContragredientAssociation`, and local compatibility
  from `cuspidalContragredientLocalCompatibility`; the unitary central character it
  needs comes from `hasUnitaryCentralCharacter_of_associatedCentralCharacter` and
  `associatedCentralCharacter`;
- temperedness of the two local components: for the first generator this is
  `witnessed_isTempered` (module `Langlands.Global.Factors.RelativePairLFactorWitnessed`);
  for the contragredient, its local component is supported on the dual unitary lattice
  element (`witnessedDualObject_support`, transported along the local compatibility),
  and `PadicSupercuspidal.exists_equiv_unitarizableSupercuspidalProduct` with
  `Classification.isTempered_of_equiv_unitarizableSupercuspidalProduct` give
  temperedness;
- unitarity of the two Weil-side local components: `S_d` and `S_e^∨` are unitary
  (`FiniteRepresentation.isUnitary_dual`), so their restrictions along a local map are
  unitary (`RelativeWeilGroup.localComponent_isUnitary`);
- two witnessed generators may carry different local maps; these are conjugate in the
  relative Weil group (`WitnessedGenerator.exists_conj_localMap`, module
  `Langlands.VirtualRepresentation.Global.WitnessedLocalMapConjugacy`), and conjugate
  maps give equal local pair classes (`localPairClass_eq_of_conj`, module
  `Langlands.Global.Factors.RelativePairLFactorWitnessed`);
- Corollaire 2.3 is applied only at the canonical finite component of the standard
  global additive character (`HeckeFunctionalEquation.standardGlobalAdditiveCharacter`)
  and its self-dual measure `Correspondence.localSelfDualHaar`. The equality of
  pairings it yields does not mention an additive character. The given nontrivial
  character `ψ` of `F_v` enters only through
  `relativeCertifiedPoleComparisons_of_pairing_eq` (module
  `Langlands.Global.Factors.RelativeWitnessedPoleOrder`), whose automorphic pole
  formula holds for every `ψ` and every self-dual measure, so no change of additive
  character for L-factors is needed.

## Content (namespace `Langlands.Global.PoleComparison`)

- `witnessed_pairing_eq_of_temperedFactor`: from
  `AssociatedTemperedFactorStatement.{uF, uW, uP, uP, uE}` and
  `IsArithmeticClassFamily c`, `⟨w_d, w_e⟩ = ⟨a_d, a_e⟩` for all witnessed generators
  `d`, `e`, where `w` and `a` are the Weil and automorphic elements. The proof applies
  Corollaire 2.3 to `(S_d, T_d, P_d)` and `(S_e^∨, T_e^∨, P')` with the local map of
  `d`. This gives a certified polynomial `P` with `L(s, S_d ⊗ S_e^∨) = 1/P(q^{-s})` for
  the canonical `ψ_v` and its self-dual measure. The second local map is then moved to
  that of `e` by conjugacy. The arithmetic order at `X = 1` is `-⟨w_d, w_e⟩`
  (`witnessed_arithmeticPairLFactor`, `orderAtOneInt_unitaryPairLFactor`). The
  multiplicity of the root `1` of `P` is `⟨a_d, a_e⟩`, because the local component of
  `P'` is supported on the contragredient of `a_e`
  (`rootMultiplicity_one_of_isAutomorphicPairLPolynomial`). The two computations of
  the same order give the equality.
- `relativeCertifiedPoleComparisons_of_temperedFactor`:
  `AssociatedTemperedFactorStatement.{uF, uW, uP, uP, uE} →
  RelativeCertifiedPoleComparisonsStatement.{uF, uW, uP}`, by
  `relativeCertifiedPoleComparisons_of_pairing_eq` applied to the equality of
  pairings.
