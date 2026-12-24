import Langlands.Endoscopy.GenericIntertwining.PositiveLine

/-! # Positive lines giving simultaneous convergence for maximal moves -/

open Filter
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

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

section General

variable {χ ψ₀ ψ₁ ψ₂ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}

/-- A presentation of the source chamber at the common Levi. It remembers
which ambient maximal split torus defines the metric on the split component. -/
structure SourceCone (χ ψ₀ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) where
  reductive : IsConnectedReductive G
  T : CommGroupScheme (Spec (CommRingCat.of F))
  a : T.toGrp ⟶ parameterScheme χ
  component : IsSplitComponent a
  data : ParabolicData χ ψ₀ T a
  source : cocharacterLattice T
  source_eq : CommGroupScheme.groupHom source ≫ a ≫ Dynamic.Affine.centralizerHom χ = ψ₀

namespace SourceCone

theorem nonempty (hG : IsConnectedReductive G)
    (h₀ : Dynamic.centralizer ψ₀ = Dynamic.centralizer χ) : Nonempty (SourceCone χ ψ₀) := by
  have := hG.smooth
  let : LocallyOfFiniteType (parameterScheme χ).X.hom := parameterScheme_locallyOfFiniteType χ
  obtain ⟨T, a, ha⟩ := (splitComponentStatement F (parameterScheme χ)
    (parameterScheme_isConnectedReductive χ hG)).1
  let d₀ := parabolicData χ ψ₀ hG h₀ T a ha
  have hZ : (Dynamic.centralizer ψ₀).IsRepresentedBy (Dynamic.Affine.centralizerHom χ) := by
    rw [h₀]
    exact Dynamic.Affine.isRepresentedBy_centralizerHom χ
  obtain ⟨ψ₀T, hψ₀T⟩ := ha.exists_cocharacter_factor_of_dynamicCentralizer ψ₀ hZ
  exact ⟨hG, T, a, ha, d₀, ψ₀T, hψ₀T⟩

variable (c : SourceCone χ ψ₀)

/-- The induced Weyl form on the split component of the common Levi. -/
def inducedForm : {B : LinearMap.BilinForm ℝ (RealTorusSpace.Vstar c.T) // B.Nondegenerate} := by
  let d₀ := c.data
  let a := c.a
  have : Finite (relativeWeylGroup d₀.r.data.i) :=
    c.reductive.finite_relativeWeylGroup d₀.r.data.i d₀.r.isCompatible.maximalSplit
  let : Fintype (relativeWeylGroup d₀.r.data.i) := Fintype.ofFinite _
  let : Mono d₀.r.data.i.hom.hom.left := d₀.r.isCompatible.maximalSplit.isSplitSubtorus.mono
  let : Mono (CommGroupScheme.groupHom d₀.r.data.f).hom.hom.left := by
    let := d₀.r.isCompatible.splitComponent.1.isSplitSubtorus.mono
    let := d₀.r.isCompatible.levi.isClosedSubgroup.mono
    let := d₀.r.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (a ≫ d₀.l ≫ d₀.p).hom.hom.left := by
      change Mono (a.hom.hom.left ≫ d₀.l.hom.hom.left ≫ d₀.p.hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) d₀.r.isCompatible.factor_comp)
  let B := weylInducedCharacterForm d₀.r.isCompatible.splitComponent.1.isSplitSubtorus.1
    d₀.r.isCompatible.maximalSplit.isSplitSubtorus.1 d₀.r.data.f d₀.r.data.i
  exact ⟨B, weylInducedCharacterForm_nondegenerate _ _ _ _⟩

def form : LinearMap.BilinForm ℝ (RealTorusSpace.Vstar c.T) := c.inducedForm.val

omit [LocallyOfFiniteType G.X.hom] in
theorem form_nondegenerate : c.form.Nondegenerate := c.inducedForm.property

def roots : Set (characterLattice c.T) :=
  {α | α ∈ relativeRoots (c.a ≫ Dynamic.Affine.centralizerHom χ) ∧
    0 < latticePairing c.T α c.source}

theorem finite_roots : c.roots.Finite :=
  (c.component.1.1.1.finite_relativeRoots (c.a ≫ Dynamic.Affine.centralizerHom χ)).subset
    fun _ h => h.1

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable (Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ))

/-- Strict positivity of the line on all source-positive relative roots. -/
def Positive : Prop :=
  Y.slope c.component.1.1.1 c.a ∈ rootThresholdRegion c.form c.roots 0

theorem exists_positive (x : unramifiedCharacters (normCharacters χ)) :
    ∃ Z : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ),
      Z.point 0 = x ∧ c.Positive Z := by
  let : LocallyOfFiniteType (parameterScheme χ).X.hom := parameterScheme_locallyOfFiniteType χ
  have hM := parameterScheme_isConnectedReductive χ c.reductive
  exact TorusLine.exists_positive c.component.1.1.1 c.a _ hM
    (rationalValuationImageMap_injective c.a hM c.component) x c.form
    c.form_nondegenerate c.roots c.source (fun _ h => h.2)

/-- Any pair whose crossings start on the positive side of the source
has an open neighborhood of full convergence at every sufficiently large
integral parameter. -/
theorem eventually_pair (hY : c.Positive Y)
    (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))
    (A : SmoothRep.{0, u, uV} ℂ (levi χ))
    (h₁ : Dynamic.centralizer ψ₁ = Dynamic.centralizer χ)
    (h₂ : Dynamic.centralizer ψ₂ = Dynamic.centralizer χ)
    (hs : CrossingSupport ψ₀ ψ₁ ψ₂)
    (h₁K : ∀ g : RationalPoint F G.X, ∃ p : parabolic ψ₁, ∃ k : K,
      g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength) :
    ∀ᶠ z in TorusLine.naturals, Y.point z ∈ interior (pairFullDomainRegion χ K hK ψ₁ h₁ ψ₂ A) := by
  let hG := c.reductive
  let T := c.T
  let a := c.a
  let ha := c.component
  let d₀ := c.data
  let ψ₀T := c.source
  have hψ₀T := c.source_eq
  have := hG.smooth
  let : LocallyOfFiniteType (parameterScheme χ).X.hom := parameterScheme_locallyOfFiniteType χ
  let d₁ := parabolicDataOnTorus χ ψ₁ hG h₁ ha d₀.r d₀.levi_comp
  let d₂ := parabolicData χ ψ₂ hG h₂ T a ha
  let o₂ := oppositeData hG
    (CommGroupScheme.groupHom (-d₂.r.splitComponentCocharacter) ≫ a ≫ d₂.l ≫ d₂.p)
  have : Finite (relativeWeylGroup d₁.r.data.i) :=
    hG.finite_relativeWeylGroup d₁.r.data.i d₁.r.isCompatible.maximalSplit
  let : Fintype (relativeWeylGroup d₁.r.data.i) := Fintype.ofFinite _
  obtain ⟨R₂, hR₂⟩ := exists_threshold_mem_pairFullDomainRegion_of_data_finiteLength χ hG K hK
    ψ₁ h₁ h₁K ψ₂ h₂ A d₁ d₂ o₂ hadm hfin
  let : Mono d₁.r.data.i.hom.hom.left := d₁.r.isCompatible.maximalSplit.isSplitSubtorus.mono
  let : Mono (CommGroupScheme.groupHom d₁.r.data.f).hom.hom.left := by
    let := d₁.r.isCompatible.splitComponent.1.isSplitSubtorus.mono
    let := d₁.r.isCompatible.levi.isClosedSubgroup.mono
    let := d₁.r.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (a ≫ d₁.l ≫ d₁.p).hom.hom.left := by
      change Mono (a.hom.hom.left ≫ d₁.l.hom.hom.left ≫ d₁.p.hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) d₁.r.isCompatible.factor_comp)
  let B₁ := weylInducedCharacterForm d₁.r.isCompatible.splitComponent.1.isSplitSubtorus.1
    d₁.r.isCompatible.maximalSplit.isSplitSubtorus.1 d₁.r.data.f d₁.r.data.i
  let D₂ := parabolicUnramifiedIntertwiningRegion d₁.r B₁ d₁.n o₂.q o₂.v R₂
  have hA : IsSplitTorus T.toGrp := ha.1.1.1
  obtain ⟨ψ₁T, hψ₁T⟩ := ha.exists_cocharacter_factor_of_dynamicCentralizer ψ₁ (by
    rw [h₁]; exact Dynamic.Affine.isRepresentedBy_centralizerHom χ)
  obtain ⟨ψ₂T, hψ₂T⟩ := ha.exists_cocharacter_factor_of_dynamicCentralizer ψ₂ (by
    rw [h₂]; exact Dynamic.Affine.isRepresentedBy_centralizerHom χ)
  have hsign := (crossingSupport_iff hA (a ≫ Dynamic.Affine.centralizerHom χ) ψ₀T ψ₁T ψ₂T).mp
    (by rw [hψ₀T, hψ₁T, hψ₂T]; exact hs)
  have hD : D₂ ⊆ interior (pairFullDomainRegion χ K hK ψ₁ h₁ ψ₂ A) :=
    interior_maximal (fun z hz => hR₂ z hz)
      (isOpen_parabolicUnramifiedIntertwiningRegion d₁.r B₁ d₁.n o₂.q o₂.v R₂)
  filter_upwards [Y.eventually_threshold hA a c.form c.finite_roots hY R₂] with z hz
  apply hD
  rw [mem_parabolicUnramifiedIntertwiningRegion d₁.r d₂.r (d₁.levi_comp.trans d₂.levi_comp.symm)
    d₁.radical o₂.represented o₂.radical]
  intro α hα h1 h2
  have hα' : α ∈ relativeRoots (a ≫ Dynamic.Affine.centralizerHom χ) := by
    rw [← d₁.levi_comp]; exact hα
  have hα₂ : α ∈ relativeRoots (a ≫ d₂.l ≫ d₂.p) := by
    rw [d₂.levi_comp]; exact hα'
  have hpos := (pos_iff_of_parabolicData χ ψ₁ hG ha d₁ ψ₁T hψ₁T α hα).mp h1
  have hneg := (neg_iff_of_parabolicData χ ψ₂ hG ha d₂ ψ₂T hψ₂T α hα₂).mp h2
  exact hz α ⟨hα', hsign α hα' hpos hneg⟩

end SourceCone

end General

open ClassicalTable SignedPermutation

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {s t e : cocharacterLattice S} {m : ℕ}
    {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m} {r : Root m}
    (C : CompactModel i) (a : Lift (datum χ) (datum ψ)) (b : Lift (datum ψ) (datum ξ))
    (P : Positions i s t e χ ψ ξ a.rep b.rep) (A : SmoothRep.{0, u, uV} ℂ (levi ψ))

variable (c : SourceCone ψ (moved χ a.rep))
    (Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous ψ))

/-- One positivity test on the source controls all three integrals. -/
theorem CompactModel.eventually_tripleDomain (hY : c.Positive Y)
    (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (move : MaximalMove v σ r)
    (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength) :
    ∀ᶠ z in TorusLine.naturals, Y.point z ∈ interior (C.tripleDomain a b P A) := by
  have hs : CrossingSupport (moved χ a.rep) ψ (moved ξ b.rep⁻¹) := by
    rw [P.source, P.target, P.middle]
    exact H.crossingSupport C.level.torus.isSplitSubtorus.1 move
  have h₀ := centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩
  have h₂ := centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩
  have h₁ : Dynamic.centralizer ψ = Dynamic.centralizer ψ := rfl
  have hself (y : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
      CrossingSupport (moved χ a.rep) (moved χ a.rep) y := by
    unfold CrossingSupport
    rw [RelativeRoot.tangentSubmodule_inf]
    exact inf_le_left
  have hleft := c.eventually_pair Y hY C.K C.compact A h₀ h₁
    (hself _) (C.iwasawa _) hadm hfin
  have hright := c.eventually_pair Y hY C.K C.compact A h₁ h₂ hs (C.iwasawa _) hadm hfin
  have houter := c.eventually_pair Y hY C.K C.compact A h₀ h₂
    (hself _) (C.iwasawa _) hadm hfin
  filter_upwards [hleft, hright, houter] with z hl hr ho
  rw [tripleDomain, interior_inter, interior_inter]
  exact ⟨hl, hr, ho⟩

/-- Through any point at the middle Levi there is a line with eventual
simultaneous convergence for the presentations on the full interior. -/
theorem CompactModel.exists_converging_line
    (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (move : MaximalMove v σ r)
    (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength)
    (x : unramifiedCharacters (normCharacters ψ)) :
    ∃ Z : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous ψ),
      Z.point 0 = x ∧ ∀ᶠ z in TorusLine.naturals,
        Z.point z ∈ (ContinuedStep.fullStart hadm hfin
          (ContinuedStep.hasInterior (C := C) (a := a) (b := b) (P := P) H move hadm hfin)).initial := by
  obtain ⟨c⟩ := SourceCone.nonempty C.level.reductive
    (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩)
  obtain ⟨Z, hZ, hpos⟩ := c.exists_positive x
  exact ⟨Z, hZ, C.eventually_tripleDomain a b P A c Z hpos H move hadm hfin⟩

end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
