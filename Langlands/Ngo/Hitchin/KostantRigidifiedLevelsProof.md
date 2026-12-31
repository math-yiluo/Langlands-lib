# From the pointed defect to rigidified levels

`kostantRigidifiedLevels` proves `KostantRigidifiedLevelsStatement`. It retains `UnframedPicardPremise` and `NeutralNormPropernessPremise` and takes the rigidified presentation as input. The construction uses the regular framing of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.5.6–4.5.7 (pp. 62–63), the fixed subgroup and rank comparison of §§4.8.4 and 4.9.3 (pp. 69–70), and the defect labels of §5.6 (pp. 100–101). The result on the full pointed chart is a derived comparison. It imposes the fixed subgroup condition at the points used in each rank calculation and requires no choice of anisotropic open.

## The given geometric fibre

`kostantPointedDefect` supplies the data through the normalization strata, the label $\delta$, and the monodromy labelling. Its conclusion at a geometric point identifies the stratum label $n$ with the original `cameralDelta`. This identification holds before testing the fixed subgroup. The predicate `valid` asks for a cocharacter basis for which the torus subgroup fixed by the second monodromy subgroup is finite and formally unramified over the geometric field. Under this condition, the same conclusion supplies `RegularFrameModels` and, by the two geometric premises, `RegularFrameLevel`. The first part of `RegularFrameLevel` is precisely the unframed affine rank equivalence up to symmetry of equality.

To use the given presentation, the proof applies `changedParameter_compares` to evaluation after base change and `pointedCentralizerComparison` to the map forgetting the pointed lift. The mark is regular by `MarkedSplitCameralProof.pointed_value`. For this comparison, `transportedLevels` uses `projectRegularMark` with the identity map on the pointed base. It restricts the given presentation to the geometric point by `rigidifiedParameterChange`, then uses `rigidifiedCurveChange` with the projected mark. The resulting presentation of the original parameter has the very same group as the prescribed geometric fibre.

The unframed rank at $n$ provides an unframed model. Applying `RegularFrameModels` to this model and the transported presentation identifies the existence of a Chevalley decomposition of affine rank $e+d$ with the unframed affine rank predicate at $d$. Here $e$ is the character lattice rank. Combining with the unframed equivalence gives $d=n$.

## Arbitrary pullbacks

For a map $v:T\to Z$ to the pointed chart, write $\delta(y)$ for the label of the stratum containing $y$. For each $t\in T$, take the geometric point over $v(t)$ defined by an algebraic closure of $\kappa(v(t))$. The hypothesis on the image supplies the fixed subgroup condition there. Specializing the geometric equivalence at the label yields Chevalley ranks with affine part $e+\delta(v(t))$.

`pullbackLevels` uses `affineDimension_of_ranks` on the pointed base, then `HasAffineDimensionAt.baseChange` for the smooth presentation. To prove uniqueness, `uniqueAt` takes the identity component of one witness, writes the other on this same component by `hasAffineDimensionAt_iff_of_component`, and uses `chevalleyQuotientUniqueness` on its geometric fibre. This argument works without a prescribed relative dimension. Cancelling the common summand $e$ gives the asserted equality of level sets by extensionality.
