# Proof of the rational matching classes of a compact regular argument

This module proves `DiagramMatchingClassesStatement`, the parametrization
and multiplicity of Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §5.4, pp. 152–153, (1)–(2), in the form stated in
`Langlands.Endoscopy.Weighted.DiagramMatchingClasses`.

`diagramMatchingClasses` applies `diagramMatchingClasses_of` to
`diagramMatchingParameter` from `DiagramMatchingParameterProof` and
`diagramMatchingRow` from `DiagramMatchingRowProof`. The reduction uses
`diagram_row_change_target` and `exists_integral_twist_representatives`
from the statement module, `componentIndex` from `RegularNormalizationProof`
and `hyperspecialMatching` from `HyperspecialMatchingProof`.

## The proof

Fix a regular row `j` of the rational Levi
chart `C` with model `M`, a rational target $\gamma$ with the same diagram
locus as the original target of the row, the compact decomposition `J` of
$\gamma$, the unramified diagram `Q` at its torsion factor, the alignment
`A` and the differential `r`.

1. **Parameter.** `DiagramMatchingParameterStatement` at the origin `O`
   gives the Galois laws for left and right translation, for the action
   `O.galois` transported through the rational integral origin. At
   $\gamma$, with the pinning, fixed regular direction, torality,
   rationality, quasi-split, regularity and commutativity hypotheses, it
   gives that the origin of the twist `Q.point.twist` is Galois fixed and a
   matching parameter `J′ : DiagramMatchingParameter A r γ J.unipotent`.
2. **Change of target.** `diagram_row_change_target C M j` with the
   equality of diagram loci gives a chart `C′` with model `M′` whose
   target at the argument of the row is $\gamma$, the row model for
   `C′ M′ j`, and the transfer of row realizations from `C′ M′` to `C M`.
3. **Row.** Specialize `DiagramMatchingRowStatement` to `C′ M′ j` and
   rewrite the target of the row there by $\gamma$. Applied to `J′`, it gives
   a rational Levi chart `ℓ` of `Q.point.twist` with a row realization
   for `C′ M′ j`, `J′.E` and `J′.Z₀`. Step 2 turns this into the realization
   for `C M j` returned by the statement. Substituting the target in the
   specialized statement before applying it to `J′` keeps the
   exponential and the Lie vector equal to `J′.E` and `J′.Z₀`.
4. **First two parts of `DiagramClassEnumeration`.** Write `T` for
   `Q.point.twist`. `exists_integral_twist_representatives` with the
   whole group, the subgroup `T.I`, the base `T.base` and the unit `T.unit`
   gives representatives whose surviving members move the base into the
   unit. For every label `k`, the first conclusion of `componentIndex`,
   with `P.abelian`, `P.contains` and `P.levi`, puts the full ambient
   centralizer of `(P.sums j).δ k` in `P.M`. The same argument appears in
   `SurvivingClasses.index_eq`.
5. **Hyperspecial parametrization.** Fix twist representatives `t`.
   `hyperspecialMatching` applies with the group `D.G`, its reductive
   integral model `D.M`, the twist `T`, the chart `ℓ`, the exponential
   `J′.E.exp` on its domain `J′.E.domain` and the vector `J′.Z₀`. Its
   Galois laws and rational origin come from step 1. The fields of
   `DiagramExponential` give stability, compatibility with conjugation,
   Galois equivariance and injectivity. The proof uses `J′.domain`,
   `J′.neutral`, `J′.stable`, `J′.centralizer` and the divisibility
   `HasAllRoots` in the third part of `J′.torus`. The row realization
   of step 3 supplies `locus`, `connected`, `torsion` and `unipotent`.
   Here `DiagramTorsion` unfolds to the required power condition. The
   ambient unit position applies to the homomorphism `R.i` and map `R.x`.
6. **Conclusions.** The first conclusion of `hyperspecialMatching` gives
   finiteness of the surviving twists. Its second conclusion with
   `Q.point.unit` (the base lies in the unit) gives nonemptiness. Its
   fourth gives a system `S` of Lie class representatives. The numbering
   by `Fin h` comes from the last conclusion for this one system, because
   a surviving twist exists. For an arbitrary system `S′` the conclusions
   for `S′` give the descent family, the locus, the covering and the
   support. The last conclusion, again with nonemptiness, gives the
   `SurvivingClasses` with their multiplicities for every numbering. The
   private lemma `and_of_nonempty` does this last rearrangement.

The local `maxHeartbeats` limit of 800000 accommodates the large terms
in `diagramMatchingClasses_of`.
