import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionStatement
import Langlands.Representation.Plancherel.ActualConjugateLeviCoherenceProof
import Langlands.Representation.Aubert.General.RationalRootAssociationCuspidalityTransport

/-! # Actual fiber comparisons at every inducing representative -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits WeylComparison ActualConjugateLeviCoherence WaldspurgerSourceNormalization
open DynamicOppositeStandardIntertwining (levi_isClosed)

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G}

section Representatives

variable {p : SemistandardSpectralIndex i} (m : LeviModel p)
  {hG : IsConnectedReductive G} (r : CocharacterPresentation hG p)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))

/-- The dynamic presentation of an actual irreducible representative is irreducible. -/
theorem dynamicInducing_isIrreducible
    (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)) :
    (dynamicInducing r A.obj).representation.IsIrreducible :=
  (SmoothRep.isIrreducible_pullbackFunctor_obj_iff _ A.obj).mpr A.property.1

/-- Every actual representative of the unitary orbit of `π` is square-integrable
modulo the split center of the dynamic presentation of `π`, for the same
quotient measure. -/
theorem dynamicInducing_squareIntegrable
    (D : LeviNormalization r.hom (dynamicInducing r π.obj))
    (A : UnitaryOrbitRepresentative m.normCharacters π) :
    IsSquareIntegrableModCentralSubgroup D.center D.central
      (dynamicInducing r A.val.obj).representation D.quotientMeasure := by
  let ν := m.normCharacters
  let c := m.unitaryCoordinates.toMulEquiv.symm
    (unitaryOrbitRepresentativeParameter ν π m.unitaryCoordinates.toMulEquiv A)
  let ψ := (unitaryUnramifiedInclusion ν c).val.toMonoidHom
  let φ := conjugationEquiv (1 : rationalPoints G) (reverseLeviMembership r)
  have hker : IsOpen ((ψ.comp φ.toMonoidHom).ker : Set (DynamicOppositeStandardIntertwining.levi r.hom)) :=
    (unramifiedCharacter_isOpen_ker ν (unitaryUnramifiedInclusion ν c)).preimage φ.continuous
  have hu : ∀ g, ‖((ψ.comp φ.toMonoidHom) g : ℂ)‖ = 1 := fun g => c.property.2 (φ g)
  have htw := isSquareIntegrableModCentralSubgroup_unitaryTwist D.center D.central
    (ψ.comp φ.toMonoidHom) hker hu D.quotientMeasure D.squareIntegrable
  let e := unitaryOrbitRepresentativeEquiv m.normCharacters π m.unitaryCoordinates.toMulEquiv A
  let e' := SmoothRep.equivOfIso ((conjugationFunctor 1 (reverseLeviMembership r)).mapIso
    (SmoothRep.mkIso e))
  exact isSquareIntegrableModCentralSubgroup_of_equiv _ _ e' _ htw

end Representatives

section Conjugate

set_option hygiene false in
set_option quotPrecheck false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G

variable {χ : Cochar} {B : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ)}
  (Db : LeviNormalization χ B) (g : rationalPoints G)

set_option hygiene false in
local notation "e" => (leviConjugation χ g).symm

/-- The preimage of an actual split center under inverse conjugation is the
actual split center of the conjugate cocharacter. -/
theorem isActualSplitCenter_conjugate :
    ActualCommonLeviV3.IsActualSplitCenter (χ ≫ (G.innerIso g).hom)
      (Db.center.comap (e).toMonoidHom) := by
  obtain ⟨Z, s, hs, hC⟩ := Db.splitCenter
  refine ⟨Z, s ≫ (parameterConjugationIso χ g).hom,
    hs.comp_iso _, ?_⟩
  ext x
  rw [Subgroup.mem_comap, hC]
  simp only [Subgroup.mem_map, MonoidHom.mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h := parameterHomeomorph_parameterConjugationIso χ g (GroupScheme.rationalPoints.map s z)
    rw [RationalPointFamily.rationalPoints_map_comp_apply]
    change DynamicOppositeStandardIntertwining.parameterHomeomorph (χ ≫ (G.innerIso g).hom) _ = x
    rw [h]
    change DynamicOppositeStandardIntertwining.parameterHomeomorph χ _ = (leviConjugation χ g).symm x at hz
    rw [hz]
    exact (leviConjugation χ g).apply_symm_apply x
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h := parameterHomeomorph_parameterConjugationIso χ g (GroupScheme.rationalPoints.map s z)
    rw [RationalPointFamily.rationalPoints_map_comp_apply] at hz
    change DynamicOppositeStandardIntertwining.parameterHomeomorph (χ ≫ (G.innerIso g).hom) _ = x at hz
    rw [h] at hz
    change DynamicOppositeStandardIntertwining.parameterHomeomorph χ _ = (leviConjugation χ g).symm x
    rw [← hz]
    exact ((leviConjugation χ g).symm_apply_apply _).symm

/-- A topological group isomorphism carries an inversion-invariant measure
to an inversion-invariant measure. -/
theorem isInvInvariant_map_continuousMulEquiv {X Y : Type*} [Group X] [Group Y]
    [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalGroup X] [IsTopologicalGroup Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (φ : X ≃ₜ* Y) (mu : Measure X) [mu.IsInvInvariant] : (mu.map φ).IsInvInvariant := by
  refine ⟨?_⟩
  change Measure.map Inv.inv (mu.map φ) = mu.map φ
  rw [Measure.map_map continuous_inv.measurable (map_continuous φ).measurable]
  have h : (Inv.inv ∘ φ : X → Y) = φ ∘ Inv.inv := funext fun x => (map_inv φ x).symm
  rw [h, ← Measure.map_map (map_continuous φ).measurable continuous_inv.measurable,
    Measure.map_inv_eq_self]

end Conjugate

section GenericPullback

universe uH₁ uH₂

variable {H₁ : Type uH₁} [Group H₁] [TopologicalSpace H₁]
  {H₂ : Type uH₂} [Group H₂] [TopologicalSpace H₂] (e : H₂ ≃ₜ* H₁)

/-- Irreducibility of a smooth pullback along a topological group isomorphism. -/
theorem smoothPullback_isIrreducible {A : SmoothRep.{0, uH₁, uV} ℂ H₁}
    (hA : A.representation.IsIrreducible) :
    (SmoothRep.pullback e A).representation.IsIrreducible :=
  (isIrreducible_comp_continuousMulEquiv_iff A.representation e).mpr hA

/-- Square-integrability modulo a central subgroup of a smooth pullback, for the
preimage of the subgroup and the pulled-back quotient measure. -/
theorem smoothPullback_squareIntegrable [IsTopologicalGroup H₁] [IsTopologicalGroup H₂]
    (C : Subgroup H₁) [C.Normal] [MeasurableSpace (H₁ ⧸ C)]
    [MeasurableSpace (H₂ ⧸ C.comap e.toMonoidHom)] [BorelSpace (H₁ ⧸ C)]
    [BorelSpace (H₂ ⧸ C.comap e.toMonoidHom)] (mu : Measure (H₁ ⧸ C)) [mu.IsHaarMeasure]
    (hC : C ≤ Subgroup.center H₁) (A : SmoothRep.{0, uH₁, uV} ℂ H₁)
    (hsq : IsSquareIntegrableModCentralSubgroup C hC A.representation mu) :
    IsSquareIntegrableModCentralSubgroup (C.comap e.toMonoidHom)
      (centralSubgroup_comap_le_center e C hC) (SmoothRep.pullback e A).representation
      (centralSubgroupPullbackMeasure e C mu) :=
  isSquareIntegrableModCentralSubgroup_pullback e C mu hC A.representation hsq

end GenericPullback

section Pullback

set_option hygiene false in
set_option quotPrecheck false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G

variable {χ ψ : Cochar} {B : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ)}
  (e : DynamicOppositeStandardIntertwining.levi ψ ≃ₜ* DynamicOppositeStandardIntertwining.levi χ)
  (Db : LeviNormalization χ B)

local instance pullbackQuotientMeasurable :
    MeasurableSpace (DynamicOppositeStandardIntertwining.levi ψ ⧸ Db.center.comap e.toMonoidHom) :=
  borel _
local instance pullbackQuotientBorel :
    BorelSpace (DynamicOppositeStandardIntertwining.levi ψ ⧸ Db.center.comap e.toMonoidHom) :=
  ⟨rfl⟩

theorem pullback_quotientHaar :
    (centralSubgroupPullbackMeasure e Db.center Db.quotientMeasure).IsHaarMeasure :=
  inferInstance

theorem pullback_quotientInversion :
    (centralSubgroupPullbackMeasure e Db.center Db.quotientMeasure).IsInvInvariant :=
  isInvInvariant_map_continuousMulEquiv _ _

theorem pullback_squareIntegrable :
    IsSquareIntegrableModCentralSubgroup (Db.center.comap e.toMonoidHom)
      (centralSubgroup_comap_le_center e Db.center Db.central)
      (SmoothRep.pullback e B).representation
      (centralSubgroupPullbackMeasure e Db.center Db.quotientMeasure) :=
  smoothPullback_squareIntegrable e Db.center Db.quotientMeasure Db.central B Db.squareIntegrable

/-- The normalization of a pulled-back inducing representation: the preimage
of the split center, with the quotient measure pulled back along the induced
isomorphism of quotients. -/
def pullbackNormalization
    (hs : ActualCommonLeviV3.IsActualSplitCenter ψ (Db.center.comap e.toMonoidHom)) :
    LeviNormalization ψ (SmoothRep.pullback e B) where
  center := Db.center.comap e.toMonoidHom
  central := centralSubgroup_comap_le_center e Db.center Db.central
  normal := inferInstance
  quotientMeasurable := inferInstance
  quotientBorel := inferInstance
  quotientMeasure := centralSubgroupPullbackMeasure e Db.center Db.quotientMeasure
  quotientHaar := pullback_quotientHaar e Db
  quotientInversion := pullback_quotientInversion e Db
  splitCenter := hs
  squareIntegrable := pullback_squareIntegrable e Db
  irreducible := smoothPullback_isIrreducible e Db.irreducible

/-- The pulled-back normalization has the original center and quotient measure
after the induced quotient isomorphism. -/
theorem pullbackNormalization_compatible
    (hs : ActualCommonLeviV3.IsActualSplitCenter ψ (Db.center.comap e.toMonoidHom)) :
    ∃ hc : (pullbackNormalization e Db hs).center.map e.toMonoidHom = Db.center,
      (pullbackNormalization e Db hs).quotientMeasure.map
        (quotientContinuousMulEquiv e Db.center (pullbackNormalization e Db hs).center hc) =
          Db.quotientMeasure :=
  ⟨Subgroup.map_comap_eq_self_of_surjective e.surjective Db.center,
    centralSubgroupPullbackMeasure_map e Db.center Db.quotientMeasure⟩

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- A normalization of the pulled-back representation is determined by the
image of its center and the image of its quotient measure. -/
theorem leviNormalization_eq_of_map {A : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi ψ)}
    (C : Subgroup (DynamicOppositeStandardIntertwining.levi χ)) [C.Normal]
    [MeasurableSpace (DynamicOppositeStandardIntertwining.levi χ ⧸ C)]
    [BorelSpace (DynamicOppositeStandardIntertwining.levi χ ⧸ C)]
    (mu : Measure (DynamicOppositeStandardIntertwining.levi χ ⧸ C))
    (D₁ D₂ : LeviNormalization ψ A)
    (h₁ : D₁.center.map e.toMonoidHom = C) (h₂ : D₂.center.map e.toMonoidHom = C)
    (hμ₁ : D₁.quotientMeasure.map (quotientContinuousMulEquiv e C D₁.center h₁) = mu)
    (hμ₂ : D₂.quotientMeasure.map (quotientContinuousMulEquiv e C D₂.center h₂) = mu) :
    D₁ = D₂ := by
  have hC : D₁.center = D₂.center := Subgroup.map_injective e.injective (h₁.trans h₂.symm)
  rcases D₁ with @⟨C₁, hc₁, hn₁, m₁, b₁, μ₁, hh₁, hi₁, hs₁, hsq₁, hir₁⟩
  rcases D₂ with @⟨C₂, hc₂, hn₂, m₂, b₂, μ₂, hh₂, hi₂, hs₂, hsq₂, hir₂⟩
  dsimp only at hC h₁ h₂ hμ₁ hμ₂
  subst hC
  have hm : m₁ = m₂ := b₁.measurable_eq.trans b₂.measurable_eq.symm
  subst hm
  have hμ : μ₁ = μ₂ :=
    (quotientContinuousMulEquiv e C C₁ h₁).toHomeomorph.measurableEmbedding.map_injective
      (hμ₁.trans hμ₂.symm)
  subst hμ
  rfl

end Pullback

section ConjugateNormalization

set_option hygiene false in
set_option quotPrecheck false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G

variable {χ : Cochar} {B : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ)}
  (Db : LeviNormalization χ B) (g : rationalPoints G)

/-- The normalization of the conjugate inducing representation obtained by
pulling back along inverse Levi conjugation. -/
def conjugateNormalization :
    LeviNormalization (χ ≫ (G.innerIso g).hom) (conjugateRepresentation χ g B) :=
  pullbackNormalization (leviConjugation χ g).symm Db (isActualSplitCenter_conjugate Db g)

variable (K : OpenSubgroup (rationalPoints G)) (k : K)

/-- At a point of the compact, the conjugate normalization has the source
center and quotient measure after inverse Levi conjugation. -/
theorem compatibleHaar_conjugateNormalization :
    CompatibleHaar χ B K k Db (conjugateNormalization Db (k : rationalPoints G)) :=
  pullbackNormalization_compatible (leviConjugation χ (k : rationalPoints G)).symm Db
    (isActualSplitCenter_conjugate Db k)

/-- A normalization of the conjugate representation that is compatible with
the source normalization is the conjugate normalization. -/
theorem eq_conjugateNormalization_of_compatibleHaar
    (Dg : LeviNormalization (χ ≫ (G.innerIso (k : rationalPoints G)).hom)
      (conjugateRepresentation χ (k : rationalPoints G) B))
    (h : CompatibleHaar χ B K k Db Dg) : Dg = conjugateNormalization Db (k : rationalPoints G) := by
  obtain ⟨hc, hμ⟩ := h
  obtain ⟨hc', hμ'⟩ := compatibleHaar_conjugateNormalization Db K k
  exact leviNormalization_eq_of_map (leviConjugation χ (k : rationalPoints G)).symm Db.center
    Db.quotientMeasure Dg _ hc hc' hμ hμ'

end ConjugateNormalization

section Source

variable {p : SemistandardSpectralIndex i} (m : LeviModel p) (d : CompactData p)
  {hG : IsConnectedReductive G} (r : CocharacterPresentation hG p)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  (D : LeviNormalization r.hom (dynamicInducing r π.obj))

/-- The normalization of the dynamic presentation of an actual representative
of the unitary orbit, with the split quotient and measure of the base object. -/
def representativeNormalization (A : UnitaryOrbitRepresentative m.normCharacters π) :
    LeviNormalization r.hom (dynamicInducing r A.val.obj) :=
  normalizationAt D (dynamicInducing r A.val.obj) (dynamicInducing_squareIntegrable m r π D A)
    (dynamicInducing_isIrreducible r A.val)

/-- The intrinsic source normalization gives the source normalization of every
representation normalized by the same split quotient and measure. -/
theorem hasSourceNormalization_normalizationAt (h : HasIntrinsicSourceNormalization d π r D)
    (B : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi r.hom))
    (hB : IsSquareIntegrableModCentralSubgroup D.center D.central B.representation
      D.quotientMeasure)
    (hi : B.representation.IsIrreducible) :
    HasSourceNormalization r.hom B (normalizationAt D B hB hi) d.compact :=
  ⟨⟨S, i, r.cocharacter, rfl, h.1⟩, h.2⟩

end Source

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
