# Opposite Jacquet Hom comparison for an admissible target

`oppositeLeviInductionHomEquivJacquetOfAdmissible` gives an additive equivalence
between `Hom_G(i_{P̄}^G B, A)` and `Hom_M(B, r_P^G A)`. It applies to represented
opposite parabolics with the same rational Levi, an admissible representation
`A` of `G(F)` and any smooth representation `B` of `M(F)`. The construction
uses the Hom chain of Renard 2026, VI.9.6, (VI.9.6.3), printed p.202 / PDF p.208,
on the smooth contragredient of `A`.

The Levi and the two radicals are identified with the centralizer and the
opposite unipotent groups of a cocharacter realizing `P` and its Levi.
`dynamic_exists_central_hasOppositeIwahoriContractionBasis` supplies a central
element and a basis of compact open subgroups with opposite Iwahori
contractions. The opposite adjoint determinants give reciprocal Haar moduli
on the common Levi. `naturalNormalizedJacquetDualityOfIwahoriContractionsOfReciprocalModulus`
then gives `r_P(D V) ≅ D(r_{P̄} V)` for an admissible `V`, where `D` is the smooth
contragredient. The proof pulls this isomorphism back to the rational points
of the represented Levi via `leviPointsEquiv`. The two embeddings agree on the
Levi, so `jacquetPullbackIsoOfEmbeddedLevi` identifies the two presentations on
the opposite side.

Bidual evaluation identifies `A` with `D² A`. Transposition identifies a map
from `i_{P̄} B` to `D² A` with a map from `D A` to `D(i_{P̄} B)`. Normalized
induction commutes with the contragredient, and first adjointness changes this
last Hom space to `Hom_M(r_{P̄}(D A), D B)`. A second transposition gives
`Hom_M(B, D(r_{P̄}(D A)))`. Dual admissibility allows the normalized Jacquet
duality isomorphism at `V = D A`, so the target is identified with `r_P(D² A)`
and then with `r_P A`. These are additive equivalences. In particular,
contragredient morphisms preserve sums because a linear functional evaluates
the sum of two images as the sum of its evaluations.

The source is David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026, VI.9.6, printed pp.201–202 / PDF pp.207–208.
Registered source `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
