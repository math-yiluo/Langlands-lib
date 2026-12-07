# `κ`-twisted traces are detected by regularly supported test functions: proof

The theorem `Langlands.BaseChange.kappaTwistedTraceRegularNonvanishing.{u, uV}` proves
`Langlands.BaseChange.KappaTwistedTraceRegularNonvanishingStatement.{u, uV}`. The field
`F : Type u` and the representation space `V : Type uV` have independent universes.

The statement covers every characteristic-zero nonarchimedean local field `F`, every `n : ℕ`
(including `n = 0`) and every group homomorphism `κ : Fˣ →* Circle`, with no continuity or
finite-order assumption on `κ`. It takes an irreducible admissible complex representation `π` of
`GL_n(F)`, a nonzero `A` with `π(g) ∘ A = κ(det g) · (A ∘ π(g))` for all `g`
(`IsKappaIntertwiner κ π A`) and a Haar measure `μ` on `GL_n(F)`. For these it gives a
Schwartz–Bruhat function `φ` supported in the regular semisimple set with
`tr(π(φ) ∘ A) ≠ 0`.

## Proof

The proof term composes three published results:

1. `determinantPreimageCharacterLocalIntegrability.{u, uV}` (module
   `Langlands.BaseChange.DeterminantPreimageCharacterLocalIntegrabilityProof`) proves
   `DeterminantPreimageCharacterLocalIntegrabilityStatement.{u, uV}`. For every open subgroup
   `N` of finite index in `Fˣ`, the character of an irreducible admissible representation of
   `det⁻¹(N) ⊆ GL_n(F)` is given by a locally integrable function. That function is locally
   constant near the elements that are regular semisimple in `GL_n(F)`. This is Harish-Chandra's
   local integrability theorem (1999, Theorem 16.3) for these groups.
2. `kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage.{u, uV}` (module
   `Langlands.BaseChange.KappaTwistedCharacterLocalIntegrabilityReduction`) proves the
   implication from (1) to `KappaTwistedCharacterLocalIntegrabilityStatement.{u, uV}`. That
   statement asserts the existence of a twisted character function: a locally integrable
   function representing `φ ↦ tr(π(φ) ∘ A)` for every Haar measure, locally constant near every
   regular semisimple element. The reduction normalizes `A` so that `A^e = 1`. Then it splits
   `π` into the eigenspaces of `A` and applies Clifford theory for the open subgroup
   `det⁻¹(ker κ)` (or `GL_n(F)` itself when `n = 0`). It uses (1) only for that subgroup.
3. `kappaTwistedTraceRegularNonvanishingFromLocalIntegrability.{u, uV}` (module
   `Langlands.BaseChange.KappaTwistedTraceRegularNonvanishingReduction`) proves the
   implication from the twisted character function to the statement. The twisted trace takes the
   value `1` on some test function, so the function is not almost everywhere zero. The
   non-regular set is null, so the function is nonzero at some regular semisimple `g`, where it
   is locally constant. The indicator of a small compact open neighbourhood of `g` inside the
   open regular semisimple set then has nonzero twisted trace.

All three results are stated at the same pair of universes `u, uV`. The term is
`kappaTwistedTraceRegularNonvanishingFromLocalIntegrability
(kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage
determinantPreimageCharacterLocalIntegrability)`.

## Sources

- Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew. Math.
  645 (2010), source ID `henniart-lemaire-2010-formules-caracteres-induction-automorphe` (PDF
  page = printed page − 40), 2.6–2.7, printed pp. 50–51, and 4.10, printed p. 77. Steps 2 and 3
  follow their route: Clifford theory for `G⁰ = ker(κ ∘ det)`, and detection of the twisted trace
  by regularly supported functions from the twisted character function.
- Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (1999), source
  ID `harish-chandra-1999-admissible-invariant-distributions`, Theorem 16.3, printed p. 75, the
  source of step 1.

Henniart and Lemaire cite Lemaire's 2005 paper for the characters of `G⁰`. Lemaire's papers of
1996, 2004 and 2005 on local integrability are not used here. Step 1 rests on Harish-Chandra's
theorem in characteristic zero, through the Lie-algebra route of the module
`Langlands.BaseChange.DeterminantPreimageCharacterLocalIntegrabilityProof`.
