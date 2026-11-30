import Langlands.Representation.Aubert.General.JacquetFiniteLengthAssembly
import Langlands.Representation.Aubert.General.PrerequisiteStatements
import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof
import Langlands.Representation.Smooth.Admissibility.HoweProof
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Classification.FiniteLengthProof
import Langlands.Representation.Exponents.LeviInductionFiniteTypeReduction
import Langlands.Representation.Exponents.ArbitraryParabolicJacquetAdmissibilityReduction
import Langlands.BruhatTits.Parabolic.QuotientCompactProof
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-!
# Normalized Jacquet restriction to dynamic Levi subgroups preserves finite length

Proof of `DynamicJacquetFiniteLengthStatement` (Renard VI.6.4 for the parabolics
`P(χ)` of cocharacters, on the point topology `rationalPointTopology F G.X`): for
a connected reductive group `G` over a nonarchimedean local field `F` and a
cocharacter `χ`, the normalized Jacquet functor from `G(F)` to `Z(χ)(F)` sends
finite-length smooth complex representations to finite-length ones.

The generic assembly `preservesFiniteLength_jacquetFunctor_of_iwahoriContraction`
is applied to the dynamic decomposition `P(χ)(F) = Z(χ)(F) ⋉ U(χ)(F)`, with
compactness of `G(F)/P(χ)(F)` (`BruhatTits.dynamicParabolicQuotientCompact`), the
opposite contraction basis of `U(χ)(F)`, `Z(χ)(F)`, `U(χ⁻¹)(F)`, finite length
implies admissible on `G(F)` (`rationalPointsFiniteLengthAdmissible`) and Howe's
criterion (`SmoothRep.rationalPointsFinitelyGeneratedAdmissibleFiniteLength`)
transported to `Z(χ)(F)`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Aubert.General

universe u uV

/-- **Howe's criterion on a dynamic Levi** (Renard VI.6.3 for `Z(χ)(F)`). Every
admissible smooth complex representation of the subgroup `Z(χ)(F) ≤ G(F)`, with the
subspace topology, that is finitely generated over the group algebra has finite
length. The closed representative `Dynamic.Affine.centralizerHom χ` of `Z(χ)` is
connected reductive (`dynamicCentralizerReductive`), and its rational points with
their own point topology are isomorphic to `Z(χ)(F)` as topological groups
(`rationalPointSubgroupHomeomorph`). -/
theorem dynamicLevi_hasFiniteLength_of_admissible_finite
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    haveI := hG.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (RationalPoint F G.X) := rationalPointTopology F G.X
    ∀ B : SmoothRep.{0, u, uV} ℂ ((Dynamic.centralizer χ).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F)))) : Subgroup (RationalPoint F G.X)),
      B.IsAdmissible →
        Module.Finite (MonoidAlgebra ℂ ((Dynamic.centralizer χ).carrier
            (Over.mk (𝟙 (Spec (CommRingCat.of F)))) : Subgroup (RationalPoint F G.X)))
          B.representation.asModule →
        B.HasFiniteLength := by
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (RationalPoint F G.X) := rationalPointTopology F G.X
  intro B hadm hfin
  have hj := Dynamic.Affine.isRepresentedBy_centralizerHom χ
  have hc := Dynamic.Affine.isClosedSubgroup_centralizerHom χ
  have hM := dynamicCentralizerReductive F G hG χ _ (Dynamic.Affine.centralizerHom χ) hc hj
  have : IsClosedImmersion (Dynamic.Affine.centralizerHom χ).hom.hom.left := hc
  have : IsAffine (Dynamic.Affine.centralizerScheme χ).X.left :=
    isAffine_of_isAffineHom (Dynamic.Affine.centralizerHom χ).hom.hom.left
  let : TopologicalSpace (RationalPoint F (Dynamic.Affine.centralizerScheme χ).X) :=
    rationalPointTopology F (Dynamic.Affine.centralizerScheme χ).X
  let e : RationalPoint F (Dynamic.Affine.centralizerScheme χ).X ≃ₜ*
      ((Dynamic.centralizer χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) :
        Subgroup (RationalPoint F G.X)) :=
    rationalPointSubgroupHomeomorph F (Dynamic.centralizer χ)
      (Dynamic.Affine.centralizerHom χ) hj hc
  have hfin' := (NoetherianRepresentation.finite_comp_surjective_iff
    B.representation e.toMonoidHom e.surjective).mp hfin
  have hadm' := isAdmissible_comp_continuousMulEquiv B.representation e hadm
  have hfl := SmoothRep.rationalPointsFinitelyGeneratedAdmissibleFiniteLength.{u, uV}
    F _ hM (SmoothRep.pullback e B) hfin' hadm'
  exact (FiniteLengthAssembly.finiteLength_comp_surjective_iff
    B.representation e.toMonoidHom e.surjective).mpr hfl

/-- **Iwahori contraction basis for every dynamic parabolic.** On the point
topology of `G(F)`, the triple `U(χ)(F)`, `Z(χ)(F)`, `U(χ⁻¹)(F)` has a compact-open
Iwahori contraction basis: the ambient-cofinal opposite basis
`RationalPointFamily.dynamic_hasOppositeIwahoriContractionBasis` restricts to
arbitrarily small open subgroups of `Z(χ)(F)` in its subspace topology. -/
theorem dynamic_hasIwahoriContractionBasis
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    haveI := hG.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (RationalPoint F G.X) := rationalPointTopology F G.X
    ∀ [LocallyCompactSpace (RationalPoint F G.X)] [NonarchimedeanGroup (RationalPoint F G.X)],
      Jacquet.HasIwahoriContractionBasis
        ((Dynamic.unipotent χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
        ((Dynamic.centralizer χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
        ((Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of F))))) := by
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (RationalPoint F G.X) := rationalPointTopology F G.X
  intro _ _
  let : T2Space F := BruhatTits.localField_t2Space F
  obtain ⟨g, hg⟩ := RationalPointFamily.dynamic_hasOppositeIwahoriContractionBasis G hG χ
  exact hg.hasIwahoriContractionBasis

/-- **Renard VI.6.4 for dynamic parabolics.** For every nonarchimedean local field
`F`, connected reductive group `G` over `F` and cocharacter `χ`, the normalized
Jacquet functor `SmoothRep ℂ G(F) ⥤ SmoothRep ℂ Z(χ)(F)` of the decomposition
`P(χ)(F) = Z(χ)(F) ⋉ U(χ)(F)`, on the point topology of `G(F)`, preserves finite
length. -/
theorem dynamicJacquetFiniteLength : DynamicJacquetFiniteLengthStatement.{u, uV} := by
  intro F _ _ _ _ G hG χ
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (RationalPoint F G.X) := rationalPointTopology F G.X
  intro _ _ hU
  have : CompactSpace (Induction.LeftQuotient
      ((Dynamic.parabolic χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))))) :=
    (BruhatTits.dynamicParabolicQuotientCompact F G hG χ).2
  exact preservesFiniteLength_jacquetFunctor_of_iwahoriContraction _ hU _
    (dynamic_hasIwahoriContractionBasis F G hG χ)
    (rationalPointsFiniteLengthAdmissible.{u, uV} F G hG)
    (dynamicLevi_hasFiniteLength_of_admissible_finite F G hG χ)

end Langlands.Aubert.General
