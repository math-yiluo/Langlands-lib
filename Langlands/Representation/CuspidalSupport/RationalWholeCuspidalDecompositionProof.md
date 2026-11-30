# Renard VI.3.5: the whole smooth category splits into cuspidal and remaining factors, proof

`Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition` proves
exactly `Langlands.CuspidalSupport.RationalWholeCuspidalCategoryDecompositionStatement.{uF, uV}`
(module `Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionStatement`).
[Statement](RationalWholeCuspidalDecompositionStatement.md)

The source is the first decomposition `M(G) = M(G)_sc × M(G)_ind` of the
theorem of VI.3.5 in David Renard, *Représentations des groupes réductifs
p-adiques*, French edition dated 9 July 2026, printed pp.146–147 / PDF
pp.152–153, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`. The
decomposition convention is that of Appendix A.IX, printed p.268 / PDF p.274.
The statement module also states the refined decomposition into cuspidal
inertia factors, `RationalCuspidalInertiaProductDecompositionStatement`; this
module does not prove that statement.

## Scope of the theorem

The theorem has no hypotheses. It covers every nonarchimedean local field `F`
of any characteristic, every connected reductive group scheme `G` over `F`,
every maximal split torus `i : T ⟶ G` and every generic cocharacter `ν`. The
point group `G(F)` carries the canonical topology `rationalPointTopology F G.X`,
with exactly the statement's premises: local compactness, `NonarchimedeanGroup`
and the Hausdorff property of `G(F)`, `StandardCocharacterStatement`,
`HasRelativeRootSystem i` and closedness of the actual standard unipotent point
subgroups. Rank zero and an empty root system are included. The field universe
`uF` and the representation-carrier universe `uV` are independent. The theorem
uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Its conclusion is `IsRationalWholeCuspidalCategoryDecomposition G i ν h hU`,
that is, `Renard.IsCategoryDecomposition` of the Bool-indexed
`rationalWholeCuspidalDecompositionProperties`: at `true`, every actual smooth
subquotient is cuspidal; at `false`, no nontrivial actual smooth subquotient is
cuspidal. Cuspidality is `IsCuspidal (parabolic i ν) (levi i ν) (unipotent i ν)
h hU`, the vanishing of every proper actual standard normalized Jacquet module,
for the semidirect family
`h := isSemidirectDecomposition_of_standardCocharacterStatement i ν hStandard hG hi hν`
and the simple-root enumeration `simpleRelativeRootFintype i hRoots
hi.isSplitSubtorus.1 ν` of the statement. Every object of the category of
smooth complex representations of `G(F)` is presented as an actual coproduct of
one component in each factor, and every morphism between objects of different
factors is zero. No irreducibility, admissibility, finite length or finite
dimension is imposed on any representation or subquotient.

## Imported results

- `Langlands.CuspidalSupport.rationalNormKernelFixedLevelFiniteness` (module
  `Langlands.Representation.CuspidalSupport.RationalNormKernelFixedLevelFinitenessProof`)
  proves condition (KF), `RationalNormKernelFixedLevelFinitenessStatement.{uF, uV}`,
  with the same binders as the target: for every compact open subgroup `K` of
  the actual norm kernel `Plancherel.rationalCommonNormKernel G`, the set
  `CompactCoefficientClass.fixedStratum K.toSubgroup` is finite.
  [Proof of (KF)](RationalNormKernelFixedLevelFinitenessProof.md)
- `Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`
  (module `Langlands.BruhatTits.SpecialCompact.JointBasisProof`) proves
  `JointSpecialCompactBasisExistenceStatement.{uF}`: one apartment datum and one
  special vertex whose special compact subgroup has the special compact
  properties, the ambient and Levi Iwasawa and Cartan comparisons and the
  simultaneous standard basis (Renard V.5.1–V.5.2).
  [Joint basis](../../BruhatTits/SpecialCompact/JointBasisProof.md)
- `Langlands.CuspidalSupport.rationalSpecialVertexCompactInputs_of_jointBasis`
  (module `Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaDecompositionReduction`)
  turns that witness into `RationalSpecialVertexCompactInputsStatement.{uF}`:
  an apartment datum `D` and a special vertex `x` such that
  `K0 = D.specialCompactSubgroup x` satisfies `SpecialCompactProperties`,
  `SimultaneousStandardBasisAt` and `FiniteCartanCovering`; the last comes from
  the proved finite positive Cartan cover `rationalPositiveCartanCover`.
  [Special-vertex inputs](RationalCuspidalInertiaDecompositionReduction.md)
- `Langlands.Aubert.General.rationalCuspidalCompactRestriction` (module
  `Langlands.Representation.Aubert.General.RationalCuspidalCompactRestrictionProof`)
  proves VI.2.1 (a) ⇒ (c), `RationalPointFamily.RationalCuspidalCompactRestrictionStatement`:
  given `D`, `x` and those three properties of `K0`, every cuspidal actual
  smooth representation `A` has compact coefficients against the entire smooth
  dual of its restriction to the norm kernel.
  [Forward direction](../Aubert/General/RationalCuspidalCompactRestrictionProof.md)
- `Langlands.Aubert.General.RationalPointFamily.rationalCompactRestrictionCuspidal`
  (module `Langlands.Representation.Aubert.General.RationalCompactRestrictionCuspidalProof`)
  proves VI.2.1 (c) ⇒ (a), `RationalPointFamily.RationalCompactRestrictionCuspidalStatement`,
  at the complete telescope of the target, without any geometric witness.
  [Converse direction](../Aubert/General/RationalCompactRestrictionCuspidalProof.md)
- `Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition_of_fixedStrata_of_comparison`
  (module `Langlands.Representation.CuspidalSupport.RationalWholeCuspidalComponents`)
  concludes `IsRationalWholeCuspidalCategoryDecomposition G i ν h hU` from the
  fixed-stratum finiteness `hstrata` for every compact open subgroup of the norm
  kernel and from the objectwise equivalence, for every actual smooth
  representation `A`, of `SmoothRep.compactRestrictionProperty
  (Plancherel.rationalCommonNormKernel G) A` with `IsCuspidal (parabolic i ν)
  (levi i ν) (unipotent i ν) h hU A`.
  [Components](RationalWholeCuspidalComponents.md)

## The implemented argument

After introducing `F, G, hG, T, i, hi`, the proof sets up the same instances as
the statement: `IsAffineHom` and smoothness from `hG`, affineness of `G.X.left`
from `isAffine_of_isAffineHom`, the monomorphism property of `i` from the split
subtorus property, and the canonical topology `rationalPointTopology F G.X` on
`G(F)`. It then introduces the three topology instances, `ν`, `hν`,
`hStandard`, `hRoots`, `hU` and the simple-root enumeration
`simpleRelativeRootFintype i hRoots hi.isSplitSubtorus.1 ν`.

1. **Special vertex.** `rationalSpecialVertexCompactInputs_of_jointBasis
   jointSpecialCompactBasisExistence`, applied to `F, G, hG, T, i, hi, ν, hν`,
   gives `D`, `x`, `hspecial`, `hprops`, `hbasis` and `hcover`.
2. **Condition (KF).** `rationalNormKernelFixedLevelFiniteness` at the same
   data gives the fixed-stratum finiteness for every compact open subgroup of
   the actual norm kernel.
3. **Comparison.** For each actual smooth representation `A`, compact
   restriction implies cuspidality by `rationalCompactRestrictionCuspidal`, and
   cuspidality implies compact restriction by
   `rationalCuspidalCompactRestriction` with the witness of step 1.
4. **Assembly.** `rationalWholeCuspidalCategoryDecomposition_of_fixedStrata_of_comparison`,
   applied to the finiteness of step 2, the semidirect family `h`, `hU` and the
   comparison of step 3, gives the conclusion.

Lean accepts the data of the imported results without transport lemmas.
`SmoothRep.compactRestrictionProperty N A` is by definition
`HasCompactSmoothDualCoefficients (SmoothRep.restrictSubgroup N A).representation`,
the form used by both VI.2.1 theorems. `rationalCuspidalCompactRestriction`
writes the point group as `RationalPoint F G.X`, and the target writes
`GroupScheme.rationalPoints G`; Lean identifies them, with the same topology and
instances. All results use the same simple-root enumeration and the same
semidirect family, so `IsCuspidal` is the same predicate throughout. The special
vertex inputs and `StandardCocharacterStatement` are at the field universe `uF`
alone.

## Comparison with the source proof

The source restricts a smooth representation `V` of `G` to the norm kernel
`⁰G`, splits it as `V_c ⊕ V_nc` by VI.3.4, deduces from uniqueness that both
summands are `G`-stable, and uses VI.2.1 to place `V_c` in `M(G)_sc` and `V_nc`
in `M(G)_ind`. The imported component construction follows this route with an
actual operator: the components of `A` are the range and the kernel of
`rationalNormKernelCompactProjector G hstrata A`, an idempotent `G(F)`-intertwining
map: the sum, pointwise finite by (KF) as in IV.1.7, of the projections onto the
compact isotypic components of the restriction of `A` to the norm kernel. Both
components are therefore `G(F)`-subrepresentations, and their literal inclusions form
the coproduct. Membership of the two components in the factors is first proved
for the compact-restriction factors, testing arbitrary actual subquotients, and
then transferred to the cuspidal factors by the comparison of step 3. The zero
morphisms between the factors come from the proved
`rationalWholeCuspidalDecompositionProperties_offDiagonalHomsZero`, an argument
by the actual image that uses neither the norm kernel nor irreducible
constituents.
