import Langlands.Endoscopy.TorusLLC.TrivialProjection
import Langlands.Endoscopy.TorusLLC.Uniqueness
import Langlands.Endoscopy.TorusLLC.Family
import Langlands.GroupScheme.Torus.WeilRestrictionSeparableNorm
import Langlands.GroupScheme.CorepresentedAffineComparison
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # The normalized correspondence for complex tori -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality
open _root_.Opposite
open scoped _root_.CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false

section Scalar

variable {F : Type} [Field F] (E : IntermediateField F (AlgebraicClosure F))
  [FiniteDimensional F E]

local notation "R" => CommRingCat.of F
local notation "A" => CommAlgCat.of (CommRingCat.of F) F
local notation "D" => Functor.obj (algSpec (CommRingCat.of F)) (op (CommAlgCat.of F F))

set_option maxHeartbeats 600000 in
/-- The scalar cocharacter on affine points sends a base unit to its image
in the extension. -/
theorem inducedPointsEquiv_scalar [TopologicalSpace F] (u : Fˣ) :
    inducedPointsEquiv E
      (cocharacterPoint (inducedTorus E) (WeilGm.scalarHom R E) u) =
        Units.map (algebraMap F E : F →* E) u := by
  let x := (gmUnits F).symm u
  let g := (Corepresented.affineSectionsIso A).hom
  have hg : Units.map g.hom.toMonoidHom (Gm.pointsEquiv (Spec R) D x) = u := by
    dsimp only [g]
    erw [Corepresented.affineSectionsIso_hom_ringHom A]
    exact (gmUnits F).apply_symm_apply u
  have h := Corepresented.map_affineSectionsIso_pointsEquiv (WeilGm.functor R E)
    (WeilGm.corepresentableBy R E) A (x ≫ (WeilGm.scalar R E).hom.hom)
  change Units.map (Algebra.TensorProduct.lTensor (S := E) E g.hom).toMonoidHom
      (WeilGm.pointsEquiv R E D (x ≫ (WeilGm.scalar R E).hom.hom)) = _ at h
  rw [WeilGm.scalar_points, ← WeilGm.scalarUnits_naturality, hg] at h
  change Units.map (Algebra.TensorProduct.rid F F E).toMonoidHom
    (Corepresented.affinePointsEquiv (WeilGm.functor R E)
      (WeilGm.corepresentableBy R E) A (x ≫ (WeilGm.scalar R E).hom.hom)) = _
  rw [← h]
  apply Units.ext
  change Algebra.TensorProduct.rid F F E ((1 : E) ⊗ₜ[F] (u : F)) = algebraMap F E u
  simp [Algebra.smul_def]

/-- There is a single embedding, so the geometric scalar cocharacter
is the indicator of the identity embedding. -/
theorem baseChange_scalar_eq_identity [CharZero F] [IsAlgClosed F] :
    cocharacterLattice.baseChange (algebraBaseMap F (AlgebraicClosure F))
      (inducedTorus E) (WeilGm.scalarHom R E) = identityCocharacter E := by
  let h := WeilGm.separable_minpoly_splits F E (AlgebraicClosure F)
  apply (WeilGm.separableEmbeddingCocharacterEquiv F E (AlgebraicClosure F) h).injective
  change WeilGm.separableEmbeddingCocharacterEquiv F E (AlgebraicClosure F) h
    (WeilGm.decompositionScalarHom R (CommRingCat.of (AlgebraicClosure F)) E) = _
  rw [WeilGm.separableEmbeddingCocharacterEquiv_scalarHom, identityCocharacter,
    AddEquiv.apply_symm_apply]
  funext τ
  have he : τ = E.val := by
    ext a
    obtain ⟨x, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F) (K := E)).2 a
    rw [AlgHom.commutes, AlgHom.commutes]
  subst τ
  classical
  simp

end Scalar

/-- The complex correspondence evaluates on cocharacters after extension
to the chosen algebraic closure. -/
def complexCorrespondence : Correspondence complexProjection := fun T hT =>
  let hs := hT.isRelativeTorus.isSplitTorus_of_isAlgClosed
  trivialCorrespondence (torusAction ℂ (AlgebraicClosure ℂ) T) T hs
    (cocharacterLattice.baseChangeEquiv (algebraBaseMap ℂ (AlgebraicClosure ℂ)) T hs)

theorem complexCorrespondence_apply (T : CommGroupScheme (Spec (CommRingCat.of ℂ)))
    (hT : IsTorus T.toGrp)
    (z : ordinaryCocycles (torusAction ℂ (AlgebraicClosure ℂ) T) complexProjection)
    (ν : cocharacterLattice T) (u : ℂˣ) :
    complexCorrespondence T hT z (cocharacterPoint T ν u) =
      AnalyticDual.coordinates _ (z.val u)
        (cocharacterLattice.baseChange (algebraBaseMap ℂ (AlgebraicClosure ℂ)) T ν) :=
  trivialCorrespondence_apply _ T hT.isRelativeTorus.isSplitTorus_of_isAlgClosed
    (cocharacterLattice.baseChangeEquiv _ T hT.isRelativeTorus.isSplitTorus_of_isAlgClosed) z ν u

set_option maxHeartbeats 800000 in
theorem complexCorrespondence_normalized :
    IsNormalizedTorusLLC complexProjection complexReciprocity complexCorrespondence := by
  refine ⟨⟨fun T hT => trivialCorrespondence_ordinary _ T
    hT.isRelativeTorus.isSplitTorus_of_isAlgClosed _, ?_⟩, ?_⟩
  · intro T U hT hU f
    apply trivialCorrespondence_natural
    exact fun ν => (cocharacterLattice.baseChange_comp _ ν f).symm
  · intro E _ z w
    have h : (inducedPointsEquiv E).symm (complexReciprocity E w) =
        cocharacterPoint (inducedTorus E) (WeilGm.scalarHom (CommRingCat.of ℂ) E) w.val :=
      (inducedPointsEquiv E).symm_apply_eq.mpr (inducedPointsEquiv_scalar E w.val).symm
    rw [h, complexCorrespondence_apply, baseChange_scalar_eq_identity]
    rfl

/-- Complex reciprocity is the abelianization map on every finite subextension. -/
theorem complexReciprocity_abelianization :
    IsWeilReciprocity complexProjection complexReciprocity := by
  intro E _
  let : TopologicalSpace E := moduleTopology ℂ E
  let : IsModuleTopology ℂ E := ⟨rfl⟩
  have hb : Function.Bijective (Units.map (algebraMap ℂ E : ℂ →* E)) :=
    Units.map_bijective (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := E))
  refine ⟨?_, ?_, ?_⟩
  · have hc : Continuous (algebraMap ℂ E) := continuous_algebraMap ℂ E
    exact (Units.continuous_map (f := (algebraMap ℂ E : ℂ →* E)) hc).comp continuous_subtype_val
  · intro a
    obtain ⟨u, hu⟩ := hb.surjective a
    exact ⟨⟨u, E.fixingSubgroup.one_mem⟩, hu⟩
  · have hi : Function.Injective (complexReciprocity E) :=
      hb.injective.comp Subtype.val_injective
    rw [MonoidHom.ker_eq_bot _ hi, commutator_eq_bot]
    apply SetLike.coe_injective
    rw [Subgroup.coe_topologicalClosure_bot, isClosed_singleton.closure_eq]
    rfl

/-- The canonical normalized complex family. Its opposite inverts the
character on every torus. -/
def complexFamily : NormalizedFamily complexProjection complexReciprocity where
  correspondence := complexCorrespondence
  abelianization := complexReciprocity_abelianization
  normalized := complexCorrespondence_normalized
  unique _ h := normalized_algClosed_eq complexReciprocity_abelianization h
    complexCorrespondence_normalized

/-- The torus law with identity reciprocity on complex units. -/
abbrev complexTorusLaw : MW.TorusLaw complexProjection := complexFamily.law

/-- The torus law with inverse reciprocity on complex units. -/
abbrev oppositeComplexTorusLaw : MW.TorusLaw complexProjection := complexFamily.opposite.law

variable (T : CommGroupScheme (Spec (CommRingCat.of ℂ))) (hT : IsTorus T.toGrp)
  (a : MW.CentralParameters complexProjection hT.isConnectedReductive_of_fieldSplitting)
  (x : rationalPoints T.toGrp)

theorem complexTorusLaw_assign :
    complexTorusLaw.assign T hT a x =
      complexCorrespondence T hT (cocharacterCocycle complexProjection T hT a)
        (rationalPointsMulEquiv T x) :=
  complexFamily.law_assign T hT a x

theorem oppositeComplexTorusLaw_assign :
    oppositeComplexTorusLaw.assign T hT a x = (complexTorusLaw.assign T hT a x)⁻¹ :=
  complexFamily.opposite_law_assign T hT a x

end Langlands.Endoscopy.TorusLLC
