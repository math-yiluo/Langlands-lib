import Langlands.Endoscopy.GenericIntertwining.CrossingSupport
import Langlands.Endoscopy.GenericIntertwining.ClassicalLevel
import Langlands.Representation.Plancherel.DynamicCommonLeviTripleDomain

/-! # Simultaneous convergence in the middle Levi of a maximal move -/

set_option maxHeartbeats 4000000
noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel Plancherel.ActualCommonLeviV3
open Aubert.General Induction DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor UnramifiedOperatorFamily
open CompactInduction

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel
  leviLocallyCompact parabolicLocallyCompact

open StandardIntertwining DynamicCommonLeviPresentationComparison DynamicCommonLeviStructuralComparison
open DynamicCommonLeviPresentationReduction DynamicCommonLeviPresentations
open Langlands.GroupScheme.MatrixRepresentation

attribute [local instance]
  equalitySubgroupMeasurable equalitySubgroupBorel equalityIntersectionMeasurable equalityIntersectionBorel
  equalityQuotientMeasurable equalityQuotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

section General

variable
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hG : IsConnectedReductive G)
  (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))

include hG in
/-- The three full domains contain a common nonempty open set when every
second crossing starts on the positive side of the source parabolic. -/
theorem CrossingSupport.exists_open_domain
    (ψ₀ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (h₀ : Dynamic.centralizer ψ₀ = Dynamic.centralizer χ)
    (ψ₁ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (h₁ : Dynamic.centralizer ψ₁ = Dynamic.centralizer χ)
    (ψ₂ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (h₂ : Dynamic.centralizer ψ₂ = Dynamic.centralizer χ)
    (hs : CrossingSupport ψ₀ ψ₁ ψ₂)
    (h₀K : ∀ g : RationalPoint F G.X, ∃ p : parabolic ψ₀, ∃ k : K,
      g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (h₁K : ∀ g : RationalPoint F G.X, ∃ p : parabolic ψ₁, ∃ k : K,
      g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength) :
    ∃ D : Set (unramifiedCharacters (normCharacters χ)), IsOpen D ∧ D.Nonempty ∧
      D ⊆ pairFullDomainRegion χ K hK ψ₀ h₀ ψ₁ A ∧
      D ⊆ pairFullDomainRegion χ K hK ψ₁ h₁ ψ₂ A ∧
      D ⊆ pairFullDomainRegion χ K hK ψ₀ h₀ ψ₂ A := by
  have := hG.smooth
  let : LocallyOfFiniteType (parameterScheme χ).X.hom := parameterScheme_locallyOfFiniteType χ
  obtain ⟨T, a, ha⟩ := (splitComponentStatement F (parameterScheme χ)
    (parameterScheme_isConnectedReductive χ hG)).1
  let d₀ := parabolicData χ ψ₀ hG h₀ T a ha
  let d₁ := parabolicDataOnTorus χ ψ₁ hG h₁ ha d₀.r d₀.levi_comp
  let d₂ := parabolicData χ ψ₂ hG h₂ T a ha
  let o₁ := oppositeData hG
    (CommGroupScheme.groupHom (-d₁.r.splitComponentCocharacter) ≫ a ≫ d₁.l ≫ d₁.p)
  let o₂ := oppositeData hG
    (CommGroupScheme.groupHom (-d₂.r.splitComponentCocharacter) ≫ a ≫ d₂.l ≫ d₂.p)
  have : Finite (relativeWeylGroup d₀.r.data.i) :=
    hG.finite_relativeWeylGroup d₀.r.data.i d₀.r.isCompatible.maximalSplit
  let : Fintype (relativeWeylGroup d₀.r.data.i) := Fintype.ofFinite _
  have : Finite (relativeWeylGroup d₁.r.data.i) :=
    hG.finite_relativeWeylGroup d₁.r.data.i d₁.r.isCompatible.maximalSplit
  let : Fintype (relativeWeylGroup d₁.r.data.i) := Fintype.ofFinite _
  obtain ⟨R₁, hR₁⟩ := exists_threshold_mem_pairFullDomainRegion_of_data_finiteLength χ hG K hK
    ψ₀ h₀ h₀K ψ₁ h₁ A d₀ d₁ o₁ hadm hfin
  obtain ⟨R₂, hR₂⟩ := exists_threshold_mem_pairFullDomainRegion_of_data_finiteLength χ hG K hK
    ψ₁ h₁ h₁K ψ₂ h₂ A d₁ d₂ o₂ hadm hfin
  obtain ⟨R₃, hR₃⟩ := exists_threshold_mem_pairFullDomainRegion_of_data_finiteLength χ hG K hK
    ψ₀ h₀ h₀K ψ₂ h₂ A d₀ d₂ o₂ hadm hfin
  let : Mono d₀.r.data.i.hom.hom.left := d₀.r.isCompatible.maximalSplit.isSplitSubtorus.mono
  let : Mono (CommGroupScheme.groupHom d₀.r.data.f).hom.hom.left := by
    let := d₀.r.isCompatible.splitComponent.1.isSplitSubtorus.mono
    let := d₀.r.isCompatible.levi.isClosedSubgroup.mono
    let := d₀.r.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (a ≫ d₀.l ≫ d₀.p).hom.hom.left := by
      change Mono (a.hom.hom.left ≫ d₀.l.hom.hom.left ≫ d₀.p.hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) d₀.r.isCompatible.factor_comp)
  let : Mono d₁.r.data.i.hom.hom.left := d₁.r.isCompatible.maximalSplit.isSplitSubtorus.mono
  let : Mono (CommGroupScheme.groupHom d₁.r.data.f).hom.hom.left := by
    let := d₁.r.isCompatible.splitComponent.1.isSplitSubtorus.mono
    let := d₁.r.isCompatible.levi.isClosedSubgroup.mono
    let := d₁.r.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (a ≫ d₁.l ≫ d₁.p).hom.hom.left := by
      change Mono (a.hom.hom.left ≫ d₁.l.hom.hom.left ≫ d₁.p.hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) d₁.r.isCompatible.factor_comp)
  let B₀ := weylInducedCharacterForm d₀.r.isCompatible.splitComponent.1.isSplitSubtorus.1
    d₀.r.isCompatible.maximalSplit.isSplitSubtorus.1 d₀.r.data.f d₀.r.data.i
  let B₁ := weylInducedCharacterForm d₁.r.isCompatible.splitComponent.1.isSplitSubtorus.1
    d₁.r.isCompatible.maximalSplit.isSplitSubtorus.1 d₁.r.data.f d₁.r.data.i
  let D₁ := parabolicUnramifiedIntertwiningRegion d₀.r B₀ d₀.n o₁.q o₁.v R₁
  let D₂ := parabolicUnramifiedIntertwiningRegion d₁.r B₁ d₁.n o₂.q o₂.v R₂
  let D₃ := parabolicUnramifiedIntertwiningRegion d₀.r B₀ d₀.n o₂.q o₂.v R₃
  have hA : IsSplitTorus T.toGrp := ha.1.1.1
  have hZ : (Dynamic.centralizer ψ₀).IsRepresentedBy (Dynamic.Affine.centralizerHom χ) := by
    rw [h₀]
    exact Dynamic.Affine.isRepresentedBy_centralizerHom χ
  obtain ⟨ψ₀T, hψ₀T⟩ := ha.exists_cocharacter_factor_of_dynamicCentralizer ψ₀ hZ
  obtain ⟨ψ₁T, hψ₁T⟩ := ha.exists_cocharacter_factor_of_dynamicCentralizer ψ₁ (by
    rw [h₁]; exact Dynamic.Affine.isRepresentedBy_centralizerHom χ)
  obtain ⟨ψ₂T, hψ₂T⟩ := ha.exists_cocharacter_factor_of_dynamicCentralizer ψ₂ (by
    rw [h₂]; exact Dynamic.Affine.isRepresentedBy_centralizerHom χ)
  have hsign := (crossingSupport_iff hA (a ≫ Dynamic.Affine.centralizerHom χ) ψ₀T ψ₁T ψ₂T).mp
    (by rw [hψ₀T, hψ₁T, hψ₂T]; exact hs)
  let roots : Set (characterLattice T) :=
    {α | α ∈ relativeRoots (a ≫ d₀.l ≫ d₀.p) ∧ 0 < latticePairing T α ψ₀T}
  obtain ⟨x, hx⟩ := rootThresholdRegion_nonempty_of_positivePairing hA B₀
    (weylInducedCharacterForm_nondegenerate _ _ _ _) roots ψ₀T (fun α hα => hα.2)
    (max R₁ (max R₂ R₃))
  obtain ⟨psi, hpsi⟩ := exists_positiveImageCharacter_extension_of_injective hA a
    (rationalValuationImageMap_injective a (parameterScheme_isConnectedReductive χ hG) ha) x
  let w := rationalCanonicalImageUnramifiedContinuousEquiv (parameterScheme χ)
    (rationalImagePositiveCharacter (parameterScheme χ) psi)
  have hre : SplitTorus.normalizedRealPart hA (w.val.toMonoidHom.comp (rationalPoints.map a)) =
      x := by
    change SplitTorus.normalizedRealPart hA
      ((rationalImageCharacterPullback (parameterScheme χ)
        (rationalImagePositiveCharacter (parameterScheme χ) psi)).comp (rationalPoints.map a)) = x
    rw [hpsi, SplitTorus.normalizedRealPart_positiveCharacter]
  have hw₁ : w ∈ D₁ := by
    rw [mem_parabolicUnramifiedIntertwiningRegion d₀.r d₁.r (d₀.levi_comp.trans d₁.levi_comp.symm)
      d₀.radical o₁.represented o₁.radical]
    intro α hα h1 _
    rw [hre]
    exact lt_of_le_of_lt (le_max_left _ _)
      (hx α ⟨hα, (pos_iff_of_parabolicData χ ψ₀ hG ha d₀ ψ₀T hψ₀T α hα).mp h1⟩)
  have hw₂ : w ∈ D₂ := by
    rw [mem_parabolicUnramifiedIntertwiningRegion d₁.r d₂.r (d₁.levi_comp.trans d₂.levi_comp.symm)
      d₁.radical o₂.represented o₂.radical]
    intro α hα h1 h2
    rw [hre]
    have hα' : α ∈ relativeRoots (a ≫ Dynamic.Affine.centralizerHom χ) := by
      rw [← d₁.levi_comp]; exact hα
    have hα₂ : α ∈ relativeRoots (a ≫ d₂.l ≫ d₂.p) := by
      rw [d₂.levi_comp]; exact hα'
    have hpos := (pos_iff_of_parabolicData χ ψ₁ hG ha d₁ ψ₁T hψ₁T α hα).mp h1
    have hneg := (neg_iff_of_parabolicData χ ψ₂ hG ha d₂ ψ₂T hψ₂T α hα₂).mp h2
    have hr : α ∈ roots := ⟨by rw [d₀.levi_comp]; exact hα', hsign α hα' hpos hneg⟩
    exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (hx α hr)
  have hw₃ : w ∈ D₃ := by
    rw [mem_parabolicUnramifiedIntertwiningRegion d₀.r d₂.r (d₀.levi_comp.trans d₂.levi_comp.symm)
      d₀.radical o₂.represented o₂.radical]
    intro α hα h1 _
    rw [hre]
    exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _))
      (hx α ⟨hα, (pos_iff_of_parabolicData χ ψ₀ hG ha d₀ ψ₀T hψ₀T α hα).mp h1⟩)
  refine ⟨D₁ ∩ D₂ ∩ D₃, ?_, ⟨w, ⟨hw₁, hw₂⟩, hw₃⟩, fun z hz => hR₁ z hz.1.1,
    fun z hz => hR₂ z hz.1.2, fun z hz => hR₃ z hz.2⟩
  exact ((isOpen_parabolicUnramifiedIntertwiningRegion d₀.r B₀ d₀.n o₁.q o₁.v R₁).inter
    (isOpen_parabolicUnramifiedIntertwiningRegion d₁.r B₁ d₁.n o₂.q o₂.v R₂)).inter
    (isOpen_parabolicUnramifiedIntertwiningRegion d₀.r B₀ d₀.n o₂.q o₂.v R₃)

end General

open ClassicalTable SignedPermutation

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {s t e : cocharacterLattice S} {m : ℕ}
    {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m} {r : Root m}
    (C : CompactModel i) (a : Lift (datum χ) (datum ψ)) (b : Lift (datum ψ) (datum ξ))
    (P : Positions i s t e χ ψ ξ a.rep b.rep) (A : SmoothRep.{0, u, uV} ℂ (levi ψ))

/-- Common parameter set for the first, second and composite standard
intertwiners, with all three parabolics expressed at the middle Levi. -/
def CompactModel.tripleDomain : Set (unramifiedCharacters (normCharacters ψ)) :=
  pairFullDomainRegion ψ C.K C.compact (moved χ a.rep)
      (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩) ψ A ∩
    (pairFullDomainRegion ψ C.K C.compact ψ rfl (moved ξ b.rep⁻¹) A ∩
      pairFullDomainRegion ψ C.K C.compact (moved χ a.rep)
        (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩) (moved ξ b.rep⁻¹) A)

/-- The three integrals of a maximal move have simultaneous full domain on
an open set for admissible inducing data of finite length. -/
theorem CompactModel.exists_open_tripleDomain
    (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (move : MaximalMove v σ r)
    (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength) :
    ∃ D, IsOpen D ∧ D.Nonempty ∧ D ⊆ C.tripleDomain a b P A := by
  have hs : CrossingSupport (moved χ a.rep) ψ (moved ξ b.rep⁻¹) := by
    rw [P.source, P.target, P.middle]
    exact H.crossingSupport C.level.torus.isSplitSubtorus.1 move
  obtain ⟨D, ho, hn, h₁, h₂, h₃⟩ := CrossingSupport.exists_open_domain ψ C.level.reductive
    C.K C.compact A (moved χ a.rep) (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩)
    ψ rfl (moved ξ b.rep⁻¹) (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩)
    hs (C.iwasawa _) (C.iwasawa _) hadm hfin
  exact ⟨D, ho, hn, fun _ hz => ⟨h₁ hz, h₂ hz, h₃ hz⟩⟩

end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
