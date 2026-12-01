# Local terms and compact support of an extension by zero

Module `Langlands.Correspondence.Laumon.ZeroExtensionLocalTermsProof`, namespace
`Langlands.Henniart.Laumon`.

`zeroExtensionLocalTerms` has type `ZeroExtensionLocalTermsStatement.{u}` (module
`Langlands.Correspondence.Laumon.EulerPoincare`). Let `X` be a smooth integral curve, separated
and of finite type, over a finite field `k : Type u` with `char k ≠ ℓ`, `U` a nonempty open with
inclusion `j`, `F` a lisse `ℓ`-adic sheaf on `U`, and `j_!F = zeroExtendedLisse k ℓ X U F` its
extension by zero, placed in degree `0`. Then:

1. `r(j_!F) = rank F` (`genericRank`, `lisseRank`);
2. at a point `z ∈ U` with finite residue field, `r_z(j_!F) = rank F`, `s_z(j_!F) = 0` and
   `a_z(j_!F) = 0` (`stalkRank`, `localSwanTerm`, `totalConductor`);
3. at a point `z ∉ U` with finite residue field, `r_z(j_!F) = 0`, `s_z(j_!F) = sw_z(F)` and
   `a_z(j_!F) = rank F + sw_z(F)`, where `sw_z(F)` is `lissePointSwan X.left ℓ U F z`;
4. `χ_c(X_k̄, j_!F) = χ_c(U_k̄, F)` (`compactEulerCharacteristic`).

## Proof

The theorem is a composition of results of the Library; it has no proof steps of its own.

- `zeroExtensionLocalTermsReduction` (module
  `Langlands.Correspondence.Laumon.ZeroExtensionLocalTermsReduction`) proves
  `ZeroExtensionLocalTermsReductionStatement.{u}`, that is,
  `LocalTermsStatement.{u} → ZeroExtensionLocalTermsStatement.{u}`. Its page explains the proof:
  the generic rank, the stalk ranks off `U` and the Euler characteristic come from the
  extension by zero directly, and the well-definedness of the local terms computes the Swan terms
  of `j_!F` on the open `U`, where its cohomology sheaves are lisse.
- `localTermsStatement_of_inputs` (module `Langlands.Correspondence.Laumon.LocalTermsReduction`)
  proves `LocalTermsStatement.{u}` from the four statements of
  `Langlands.Correspondence.Laumon.LocalTermsInputs`.
- These four statements are proved by
  - `lisseStalkDimension : LisseStalkDimensionStatement.{u}` (module
    `Langlands.Correspondence.Laumon.LisseStalkDimension`): on an open where `𝓗^i K` is lisse,
    its geometric stalks at points with finite residue field have the dimension of its generic
    geometric stalk;
  - `pointCompletionChoiceExistence : PointCompletionChoiceExistenceStatement.{u}` (module
    `Langlands.Correspondence.Laumon.PointCompletionChoiceExistence`): a completion choice
    exists at every point with finite residue field;
  - `completionSwanIndependence : CompletionSwanIndependenceStatement.{u}` (module
    `Langlands.Correspondence.Laumon.CompletionSwanIndependence`): the Swan conductor
    `completionSwan` of a lisse sheaf does not depend on the completion choice;
  - `unramifiedCompletionSwan : UnramifiedCompletionSwanStatement.{u}` (module
    `Langlands.Correspondence.Laumon.UnramifiedCompletionSwan`): it vanishes at the points of
    the open where the sheaf is lisse.

So `zeroExtensionLocalTerms` is
`zeroExtensionLocalTermsReduction
  (localTermsStatement_of_inputs lisseStalkDimension pointCompletionChoiceExistence
    completionSwanIndependence unramifiedCompletionSwan)`.

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210, literature id `laumon-1987-fourier-weil`: (2.2.1),
p. 155, defines `r(F)`, `r_x(F)`, `s_x(F)` and `a_x(F) = r(F) + s_x(F) − r_x(F)` and extends them
to complexes by additivity; Théorème (2.2.1.2), p. 156, the Grothendieck–Ogg–Shafarevich formula,
whose sum for `j_!F` runs over the points off `U` with the values above. Laumon does not write
out the values for `j_!F`; they are the definitions evaluated on `j_!F`.

## Axioms

`#print axioms Langlands.Henniart.Laumon.zeroExtensionLocalTerms` reports `propext`,
`Classical.choice` and `Quot.sound`.
