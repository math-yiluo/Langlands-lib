import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSourceModelComparison
import Langlands.Representation.Plancherel.FormalDegreePullbackProof

/-! # Model independence of the semistandard source character Haar, packets and forms

Proves `ModelSourceComparisonStatement`: for two Levi models with equal split centers, the source
character Haar measure, the actual packet functions and the weighted orbit forms do not depend on
the model. The final theorem is `modelSourceComparison`. -/

noncomputable section

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Plancherel Langlands.Aubert.General
open Langlands.Plancherel.DynamicOppositeStandardIntertwining
open Langlands.Plancherel.DynamicOppositeCanonicalScalar

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.SourceModelComparison

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean

attribute [local instance]
  SourceMeasure.modelAffineHom SourceMeasure.modelAffine SourceMeasure.modelSmooth
  SourceMeasure.modelFiniteType SourceMeasure.modelTopology SourceMeasure.modelNonarchimedean

attribute [local instance]
  SourceMeasure.intrinsicQuotientMeasurable SourceMeasure.intrinsicQuotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {p : SemistandardSpectralIndex i} (hG : IsConnectedReductive G) (m n : LeviModel p)
  (r : CocharacterPresentation hG p) (d : CompactData p)

variable (hsm : ModelSmoothComparisonStatement.{u, uV} (F := F) (G := G) (i := i))
  (pi : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))


section Haar

omit [LocallyOfFiniteType G.X.hom] in
/-- Membership in the restriction kernel of a split component, read on the literal Levi. -/
theorem mem_restrictKer_iff (k : LeviModel p) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] (s : T.toGrp ⟶ k.scheme)
    (χ : unitaryUnramifiedCharacters (fun ψ => (rationalNormCharacters k.scheme ψ).toMul)) :
    χ ∈ (rationalUnitaryUnramifiedCharacterRestrict s).toMonoidHom.ker ↔
      ∀ x ∈ k.splitCenter s, χ.val (k.pointHomeomorph.symm x) = 1 := by
  rw [mem_rationalUnitaryUnramifiedCharacterRestrict_ker]
  constructor
  · rintro h _ ⟨y, ⟨t, rfl⟩, rfl⟩
    change χ.val (k.pointHomeomorph.symm (k.pointHomeomorph (rationalPoints.map s t))) = 1
    rw [ContinuousMulEquiv.symm_apply_apply]
    exact h t
  · intro h t
    have ht := h (k.pointHomeomorph (rationalPoints.map s t)) ⟨_, ⟨t, rfl⟩, rfl⟩
    rwa [ContinuousMulEquiv.symm_apply_apply] at ht

/-- The intrinsic unitary characters of the two models, identified through the literal Levi. -/
def intrinsicModelEquiv :
    unitaryUnramifiedCharacters (fun ψ => (rationalNormCharacters m.scheme ψ).toMul) ≃*
      unitaryUnramifiedCharacters (fun ψ => (rationalNormCharacters n.scheme ψ).toMul) :=
  ((SourceMeasure.unitaryCharacterHomeomorph m).toMulEquiv.trans
    (unitaryModelHomeomorph m n).toMulEquiv).trans
      (SourceMeasure.unitaryCharacterHomeomorph n).symm.toMulEquiv

theorem intrinsicModelEquiv_apply
    (χ : unitaryUnramifiedCharacters (fun ψ => (rationalNormCharacters m.scheme ψ).toMul))
    (y : rationalPoints n.scheme) :
    (intrinsicModelEquiv m n χ).val y = χ.val (m.pointHomeomorph.symm (n.pointHomeomorph y)) :=
  rfl

variable {A B : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffine A.X.left] [IsAffine B.X.left]
  (a : A.toGrp ⟶ m.scheme) (ha : IsSplitComponent a)
  (b : B.toGrp ⟶ n.scheme) (hb : IsSplitComponent b)

/-- Equal split centers give restriction kernels of equal cardinality. -/
theorem restrictKer_card (hc : m.splitCenter a = n.splitCenter b) :
    Nat.card (rationalUnitaryUnramifiedCharacterRestrict a).toMonoidHom.ker =
      Nat.card (rationalUnitaryUnramifiedCharacterRestrict b).toMonoidHom.ker := by
  refine Nat.card_congr (Equiv.subtypeEquiv (intrinsicModelEquiv m n).toEquiv ?_)
  intro χ
  change χ ∈ (rationalUnitaryUnramifiedCharacterRestrict a).toMonoidHom.ker ↔
    intrinsicModelEquiv m n χ ∈ (rationalUnitaryUnramifiedCharacterRestrict b).toMonoidHom.ker
  rw [mem_restrictKer_iff, mem_restrictKer_iff, hc]
  constructor
  · intro h x hx
    rw [intrinsicModelEquiv_apply, ContinuousMulEquiv.apply_symm_apply]
    exact h x hx
  · intro h x hx
    have hx' := h x hx
    rwa [intrinsicModelEquiv_apply, ContinuousMulEquiv.apply_symm_apply] at hx'

variable (hindexA : (RenardCartan.splitValuationImage a).FiniteIndex)
  (hindexB : (RenardCartan.splitValuationImage b).FiniteIndex)

/-- Part one: the character Haar measure does not depend on the model. -/
theorem unitaryCharacterHaar_model (hc : m.splitCenter a = n.splitCenter b) :
    Measure.map (unitaryModelHomeomorph m n)
        (SourceMeasure.unitaryCharacterHaar m a ha hindexA) =
      SourceMeasure.unitaryCharacterHaar n b hb hindexB := by
  let : CompactSpace (unitaryUnramifiedCharacters n.normCharacters) :=
    n.unitaryCoordinates.symm.toHomeomorph.compactSpace
  let eM := SourceMeasure.unitaryCharacterHomeomorph m
  let eN := SourceMeasure.unitaryCharacterHomeomorph n
  let e := eM.trans (unitaryModelHomeomorph m n)
  unfold SourceMeasure.unitaryCharacterHaar
  rw [rationalUnitaryUnramifiedCharacterHaar_eq_smul_probability,
    rationalUnitaryUnramifiedCharacterHaar_eq_smul_probability,
    Measure.map_smul _ (map_continuous eM).measurable.aemeasurable,
    Measure.map_smul _ (map_continuous (unitaryModelHomeomorph m n)).measurable.aemeasurable,
    Measure.map_smul _ (map_continuous eN).measurable.aemeasurable, restrictKer_card m n a b hc]
  congr 1
  rw [Measure.map_map (map_continuous (unitaryModelHomeomorph m n)).measurable
    (map_continuous eM).measurable]
  change Measure.map e (rationalUnitaryUnramifiedProbabilityHaar m.scheme) =
    Measure.map eN (rationalUnitaryUnramifiedProbabilityHaar n.scheme)
  have : (Measure.map e (rationalUnitaryUnramifiedProbabilityHaar m.scheme)).IsHaarMeasure :=
    e.isHaarMeasure_map _
  have : (Measure.map eN (rationalUnitaryUnramifiedProbabilityHaar n.scheme)).IsHaarMeasure :=
    eN.isHaarMeasure_map _
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end Haar

section FormCongr

open CompactInduction in
/-- Two degree-normalized product forms agree once the two formal degrees agree. -/
theorem formalDegreeProductForm_congr
    {X : Type u} [Group X] [TopologicalSpace X] [LocallyCompactSpace X]
    [NonarchimedeanGroup X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {P M U : Subgroup X} [LocallyCompactSpace P]
    {h : IsSemidirectDecomposition P M U} {hU : IsClosed (U : Set X)} {hP : IsClosed (P : Set X)}
    {K : OpenSubgroup X} {hK : IsCompact (K : Set X)} {hPK : ∀ g : X, ∃ q ∈ P, ∃ k ∈ K, g = q * k}
    {hX : ∀ g : X, Measure.modularCharacter g = 1}
    {hδ : ∀ q : P, Measure.modularCharacter q =
      (HaarModulus.closedRestrictCharacter U hU P h.le_normalizer q : ℝ≥0)}
    {Y : SmoothRep.{0, u, uV} ℂ M} {hcof : CompactOpenCofinal M}
    {C₁ : Subgroup M} [C₁.Normal] {hC₁ : C₁ ≤ Subgroup.center M}
    [MeasurableSpace (M ⧸ C₁)] [BorelSpace (M ⧸ C₁)]
    {μ₁ : Measure (M ⧸ C₁)} [μ₁.IsHaarMeasure] [μ₁.IsInvInvariant]
    {hsq₁ : IsSquareIntegrableModCentralSubgroup C₁ hC₁ Y.representation μ₁}
    {C₂ : Subgroup M} [C₂.Normal] {hC₂ : C₂ ≤ Subgroup.center M}
    [MeasurableSpace (M ⧸ C₂)] [BorelSpace (M ⧸ C₂)]
    {μ₂ : Measure (M ⧸ C₂)} [μ₂.IsHaarMeasure] [μ₂.IsInvInvariant]
    {hsq₂ : IsSquareIntegrableModCentralSubgroup C₂ hC₂ Y.representation μ₂}
    {hi : Y.representation.IsIrreducible}
    (hdeg : representationFormalDegree C₁ hC₁ μ₁ hcof hsq₁ hi =
      representationFormalDegree C₂ hC₂ μ₂ hcof hsq₂ hi) :
    formalDegreeProductForm h hU hP K hK hPK hX hδ Y hcof C₁ hC₁ μ₁ hsq₁ hi =
      formalDegreeProductForm h hU hP K hK hPK hX hδ Y hcof C₂ hC₂ μ₂ hsq₂ hi := by
  obtain ⟨b⟩ := isUnitarizable_of_isSquareIntegrableModCentralSubgroup C₁ hC₁ μ₁ hcof hsq₁
  rw [formalDegreeProductForm_eq h hU hP K hK hPK hX hδ Y hcof C₁ hC₁ μ₁ hsq₁ hi b,
    formalDegreeProductForm_eq h hU hP K hK hPK hX hδ Y hcof C₂ hC₂ μ₂ hsq₂ hi b]
  have key : ∀ (x y : ℝ) (hx : 0 < x) (hy : 0 < y), x = y →
      (productForm h hU hP K hK hPK hX hδ Y hcof hsq₁.1 b).rescale x hx =
        (productForm h hU hP K hK hPK hX hδ Y hcof hsq₂.1 b).rescale y hy := by
    rintro x _ hx hy rfl
    rfl
  exact key _ _ _ _ (by rw [hdeg])

end FormCongr

section Orbit

variable {A B : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffine A.X.left] [IsAffine B.X.left]
  (a : A.toGrp ⟶ m.scheme) (ha : IsSplitComponent a)
  (b : B.toGrp ⟶ n.scheme) (hb : IsSplitComponent b)
  [(m.splitCenter a).Normal] [(n.splitCenter b).Normal]
  [(rationalPoints.map a).range.Normal] [(rationalPoints.map b).range.Normal]
  (hc : m.splitCenter a = n.splitCenter b)
  [MeasurableSpace (levi p ⧸ m.splitCenter a)] [BorelSpace (levi p ⧸ m.splitCenter a)]
  [MeasurableSpace (levi p ⧸ n.splitCenter b)] [BorelSpace (levi p ⧸ n.splitCenter b)]
  (mu : Measure (levi p ⧸ m.splitCenter a)) [mu.IsHaarMeasure] [mu.IsInvInvariant]

set_option hygiene false in
local notation "CM" => m.splitCenter a
set_option hygiene false in
local notation "hCM" => m.splitCenter_le_center a ha
set_option hygiene false in
local notation "CN" => n.splitCenter b
set_option hygiene false in
local notation "hCN" => n.splitCenter_le_center b hb
set_option hygiene false in
local notation "muN" => quotientModelHaar m n a b hc mu
set_option hygiene false in
local notation "UMH" => unitaryModelHomeomorph m n

include hc in
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom]
  [IsAffine A.X.left] [IsAffine B.X.left] [(m.splitCenter a).Normal] [(n.splitCenter b).Normal]
  [(rationalPoints.map a).range.Normal] [(rationalPoints.map b).range.Normal]
  [MeasurableSpace (levi p ⧸ m.splitCenter a)] [BorelSpace (levi p ⧸ m.splitCenter a)]
  [MeasurableSpace (levi p ⧸ n.splitCenter b)] [BorelSpace (levi p ⧸ n.splitCenter b)] in
/-- The identity of the literal Levi carries the first split center onto the second. -/
theorem splitCenter_map_refl :
    (m.splitCenter a).map (ContinuousMulEquiv.refl (levi p)).toMonoidHom = n.splitCenter b := by
  change (m.splitCenter a).map (MonoidHom.id (levi p)) = n.splitCenter b
  simpa only [Subgroup.map_id] using hc

omit [IsAffine A.X.left] [IsAffine B.X.left] [(rationalPoints.map a).range.Normal]
  [(rationalPoints.map b).range.Normal] [mu.IsInvInvariant] in
/-- Square integrability for `mu` and for its transported Haar measure are equivalent. -/
theorem isSquareIntegrable_model_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (levi p) V) :
    IsSquareIntegrableModCentralSubgroup CM hCM ρ mu ↔
      IsSquareIntegrableModCentralSubgroup CN hCN ρ muN := by
  have h := isSquareIntegrableModCentralSubgroup_comp_iff (ContinuousMulEquiv.refl (levi p))
    (n.splitCenter b) (n.splitCenter_le_center b hb) (m.splitCenter a)
    (m.splitCenter_le_center a ha) (splitCenter_map_refl m n a b hc) muN mu rfl ρ
  have hρ : ρ.comp (ContinuousMulEquiv.refl (levi p)).toMonoidHom = ρ :=
    MonoidHom.ext fun _ => rfl
  rwa [hρ] at h

omit [IsAffine A.X.left] [IsAffine B.X.left] [(rationalPoints.map a).range.Normal]
  [(rationalPoints.map b).range.Normal] in
/-- The formal degree for `mu` equals the formal degree for its transported Haar measure. -/
theorem formalDegree_model {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (levi p) V) (hcof : CompactOpenCofinal (levi p))
    (hM : IsSquareIntegrableModCentralSubgroup CM hCM ρ mu)
    (hN : IsSquareIntegrableModCentralSubgroup CN hCN ρ muN) (hi : ρ.IsIrreducible) :
    representationFormalDegree CN hCN muN hcof hN hi =
      representationFormalDegree CM hCM mu hcof hM hi := by
  have hρ : ρ.comp (ContinuousMulEquiv.refl (levi p)).toMonoidHom = ρ :=
    MonoidHom.ext fun _ => rfl
  have key : ∀ (σ : Representation ℂ (levi p) V) (_hσ : σ = ρ)
      (h1 : IsSquareIntegrableModCentralSubgroup CM hCM σ mu) (h2 : σ.IsIrreducible),
      representationFormalDegree CM hCM mu hcof h1 h2 =
        representationFormalDegree CM hCM mu hcof hM hi := by
    rintro σ rfl h1 h2
    rfl
  have hM' : IsSquareIntegrableModCentralSubgroup CM hCM
      (ρ.comp (ContinuousMulEquiv.refl (levi p)).toMonoidHom) mu := by
    rw [hρ]
    exact hM
  have hi' :
      Representation.IsIrreducible (ρ.comp (ContinuousMulEquiv.refl (levi p)).toMonoidHom) := by
    rw [hρ]
    exact hi
  refine (representationFormalDegree_pullback (ContinuousMulEquiv.refl (levi p))
    (n.splitCenter b) (n.splitCenter_le_center b hb) (m.splitCenter a)
    (m.splitCenter_le_center a ha) (splitCenter_map_refl m n a b hc) muN mu rfl
    hcof hcof hN hi hM' hi').trans ?_
  exact key _ hρ _ _

omit [IsAffine A.X.left] [IsAffine B.X.left] [(rationalPoints.map a).range.Normal]
  [(rationalPoints.map b).range.Normal] [mu.IsInvInvariant] in
/-- Being a discrete-series class does not depend on the model. -/
theorem isDiscreteSeriesClass_model_iff
    (ω : SmoothDualClass.{0, u, uV} (k := ℂ) (G := levi p)) :
    IsDiscreteSeriesClass CM hCM mu ω ↔ IsDiscreteSeriesClass CN hCN muN ω := by
  induction ω using Quotient.inductionOn with
  | h π => exact isSquareIntegrable_model_iff m n a ha b hb hc mu π.obj.representation

/-- The same smooth class, viewed as a discrete-series class for the second model. -/
def classModel (ω : DiscreteSeriesClass.{u, uV} CM hCM mu) :
    DiscreteSeriesClass.{u, uV} CN hCN muN :=
  ⟨ω.val, (isDiscreteSeriesClass_model_iff m n a ha b hb hc mu ω.val).mp ω.property⟩

/-- The same smooth class, viewed as a discrete-series class for the first model. -/
def classModelInv (ω : DiscreteSeriesClass.{u, uV} CN hCN muN) :
    DiscreteSeriesClass.{u, uV} CM hCM mu :=
  ⟨ω.val, (isDiscreteSeriesClass_model_iff m n a ha b hb hc mu ω.val).mpr ω.property⟩

variable (hindexA : (RenardCartan.splitValuationImage a).FiniteIndex)
  (hindexB : (RenardCartan.splitValuationImage b).FiniteIndex)
  (hsq : IsSquareIntegrableModCentralSubgroup (m.splitCenter a)
    (m.splitCenter_le_center a ha) pi.obj.representation mu)

set_option hygiene false in
local notation "hsqN" => squareIntegrable_modelHaar m n pi a ha b hb hc mu hsq
set_option hygiene false in
local notation "omegaM" => discreteSeriesClass CM hCM mu pi hsq
set_option hygiene false in
local notation "omegaN" => discreteSeriesClass CN hCN muN pi hsqN
set_option hygiene false in
local notation "OM" => discreteSeriesOrbit CM hCM mu m.normCharacters omegaM
set_option hygiene false in
local notation "ON" => discreteSeriesOrbit CN hCN muN n.normCharacters omegaN
set_option hygiene false in
local notation "mapM" => discreteSeriesOrbitMap CM hCM mu m.normCharacters omegaM
set_option hygiene false in
local notation "mapN" => discreteSeriesOrbitMap CN hCN muN n.normCharacters omegaN

/-- The twist orbit of the first model, mapped identically on classes into the second. -/
def orbitModel (x : OM) : ON :=
  ⟨classModel m n a ha b hb hc mu x.val, by
    obtain ⟨z, hz⟩ := (mem_discreteSeriesOrbit_iff _ _ _ _ _ _).mp x.property
    exact (mem_discreteSeriesOrbit_iff _ _ _ _ _ _).mpr
      ⟨UMH z, by have h := congrArg Subtype.val hz; exact Subtype.ext h⟩⟩

/-- The inverse identification of the twist orbits. -/
def orbitModelInv (x : ON) : OM :=
  ⟨classModelInv m n a ha b hb hc mu x.val, by
    obtain ⟨z, hz⟩ := (mem_discreteSeriesOrbit_iff _ _ _ _ _ _).mp x.property
    exact (mem_discreteSeriesOrbit_iff _ _ _ _ _ _).mpr
      ⟨(UMH).symm z, by have h := congrArg Subtype.val hz; exact Subtype.ext h⟩⟩

omit [IsAffine A.X.left] [IsAffine B.X.left] [(rationalPoints.map a).range.Normal]
  [(rationalPoints.map b).range.Normal] [mu.IsInvInvariant] in
/-- The orbit identification sends the twist of the base class by `z` to its twist by `z`. -/
theorem orbitModel_orbitMap (z : unitaryUnramifiedCharacters m.normCharacters) :
    orbitModel m n pi a ha b hb hc mu hsq (mapM z) = mapN (UMH z) :=
  rfl

omit [IsAffine A.X.left] [IsAffine B.X.left] [(rationalPoints.map a).range.Normal]
  [(rationalPoints.map b).range.Normal] [mu.IsInvInvariant] in
/-- The inverse orbit identification on twists of the base class. -/
theorem orbitModelInv_orbitMap (z : unitaryUnramifiedCharacters n.normCharacters) :
    orbitModelInv m n pi a ha b hb hc mu hsq (mapN z) = mapM ((UMH).symm z) :=
  rfl

omit [IsAffine A.X.left] [IsAffine B.X.left] [(rationalPoints.map a).range.Normal]
  [(rationalPoints.map b).range.Normal] [mu.IsInvInvariant] in
/-- The orbit identification matches the classes of corresponding unitary representatives. -/
theorem orbitModel_representative (D : UnitaryOrbitRepresentative m.normCharacters pi) :
    orbitModel m n pi a ha b hb hc mu hsq
        (unitaryOrbitRepresentativeDiscreteSeriesOrbit m.normCharacters pi CM hCM mu hsq D) =
      unitaryOrbitRepresentativeDiscreteSeriesOrbit n.normCharacters pi CN hCN muN hsqN
        (m.representativeModelEquiv n pi D) :=
  rfl

/-- The orbit identification is a homeomorphism for the stabilizer-quotient topologies. -/
def orbitModelHomeomorph : OM ≃ₜ ON where
  toFun := orbitModel m n pi a ha b hb hc mu hsq
  invFun := orbitModelInv m n pi a ha b hb hc mu hsq
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine (isOpenQuotientMap_discreteSeriesOrbitMap CM hCM mu m.normCharacters
      omegaM).isQuotientMap.continuous_iff.mpr ?_
    have hcomp : orbitModel m n pi a ha b hb hc mu hsq ∘ mapM = mapN ∘ UMH :=
      funext (orbitModel_orbitMap m n pi a ha b hb hc mu hsq)
    rw [hcomp]
    exact (continuous_discreteSeriesOrbitMap CN hCN muN n.normCharacters omegaN).comp
      (map_continuous (UMH))
  continuous_invFun := by
    refine (isOpenQuotientMap_discreteSeriesOrbitMap CN hCN muN n.normCharacters
      omegaN).isQuotientMap.continuous_iff.mpr ?_
    have hcomp : orbitModelInv m n pi a ha b hb hc mu hsq ∘ mapN = mapM ∘ (UMH).symm :=
      funext (orbitModelInv_orbitMap m n pi a ha b hb hc mu hsq)
    rw [hcomp]
    exact (continuous_discreteSeriesOrbitMap CM hCM mu m.normCharacters omegaM).comp
      (map_continuous (UMH).symm)

omit [IsAffine A.X.left] [IsAffine B.X.left] [(rationalPoints.map a).range.Normal]
  [(rationalPoints.map b).range.Normal] [mu.IsInvInvariant] in
theorem orbitModelHomeomorph_apply (x : OM) :
    orbitModelHomeomorph m n pi a ha b hb hc mu hsq x = orbitModel m n pi a ha b hb hc mu hsq x :=
  rfl

omit [IsAffine A.X.left] [IsAffine B.X.left] [(rationalPoints.map a).range.Normal]
  [(rationalPoints.map b).range.Normal] [mu.IsInvInvariant] in
/-- The self-twist groups of the two base classes have the same cardinality. -/
theorem stabilizer_card_model :
    Nat.card (discreteSeriesStabilizer CN hCN muN n.normCharacters omegaN) =
      Nat.card (discreteSeriesStabilizer CM hCM mu m.normCharacters omegaM) := by
  refine (Nat.card_congr (Equiv.subtypeEquiv (UMH).toMulEquiv.toEquiv ?_)).symm
  intro z
  change z • omegaM = omegaM ↔ UMH z • omegaN = omegaN
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  · intro h
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'

omit [mu.IsInvInvariant] in
/-- The normalized orbit measure of the first model is carried to that of the second. -/
theorem map_normalizedOrbitMeasure_model :
    Measure.map (orbitModelHomeomorph m n pi a ha b hb hc mu hsq)
        (SourceMeasure.normalizedOrbitMeasure m a ha hindexA mu omegaM) =
      SourceMeasure.normalizedOrbitMeasure n b hb hindexB muN omegaN := by
  have := SourceMeasure.finite_literalDiscreteSeriesStabilizer m a ha hindexA mu omegaM
  have := SourceMeasure.finite_literalDiscreteSeriesStabilizer n b hb hindexB muN omegaN
  let Φ := orbitModelHomeomorph m n pi a ha b hb hc mu hsq
  have hΦ : Measurable Φ := Φ.continuous.measurable
  have hM : Measurable mapM :=
    (continuous_discreteSeriesOrbitMap CM hCM mu m.normCharacters omegaM).measurable
  have hN : Measurable mapN :=
    (continuous_discreteSeriesOrbitMap CN hCN muN n.normCharacters omegaN).measurable
  have hU : Measurable (UMH) := (map_continuous (UMH)).measurable
  rw [SourceMeasure.normalizedOrbitMeasure_eq_smul_map,
    SourceMeasure.normalizedOrbitMeasure_eq_smul_map,
    Measure.map_smul _ hΦ.aemeasurable, Measure.map_map hΦ hM,
    stabilizer_card_model m n pi a ha b hb hc mu hsq]
  congr 1
  have hcomp : Φ ∘ mapM = mapN ∘ UMH :=
    funext (orbitModel_orbitMap m n pi a ha b hb hc mu hsq)
  rw [hcomp, ← Measure.map_map hN hU,
    unitaryCharacterHaar_model m n a ha b hb hindexA hindexB hc]

omit [mu.IsInvInvariant] in
/-- Integrals over the second orbit are integrals over the first orbit. -/
theorem integral_orbitModel (f : ON → ℂ) :
    ∫ ω, f ω ∂(SourceMeasure.normalizedOrbitMeasure n b hb hindexB muN omegaN) =
      ∫ x, f (orbitModel m n pi a ha b hb hc mu hsq x)
        ∂(SourceMeasure.normalizedOrbitMeasure m a ha hindexA mu omegaM) := by
  rw [← map_normalizedOrbitMeasure_model m n pi a ha b hb hc mu hindexA hindexB hsq]
  exact integral_map_equiv (orbitModelHomeomorph m n pi a ha b hb hc mu hsq).toMeasurableEquiv f

variable (q : OrbitPacketData r pi)

omit [IsAffine A.X.left] [IsAffine B.X.left] [(rationalPoints.map a).range.Normal]
  [(rationalPoints.map b).range.Normal] [mu.IsInvInvariant] in
/-- The orbit Plancherel weight is unchanged by the orbit identification. -/
theorem orbitDensity_model (x : OM) :
    SourceForm.orbitDensity hG n r pi CN hCN muN hsqN q (orbitModel m n pi a ha b hb hc mu hsq x) =
      SourceForm.orbitDensity hG m r pi CM hCM mu hsq q x := by
  obtain ⟨z, rfl⟩ := (isOpenQuotientMap_discreteSeriesOrbitMap CM hCM mu m.normCharacters
    omegaM).surjective x
  rw [orbitModel_orbitMap]
  unfold SourceForm.orbitDensity
  rw [SourceDensity.orbitPlancherelWeight_orbitMap, SourceDensity.orbitPlancherelWeight_orbitMap]
  congr 1
  apply Subtype.ext
  ext1 y
  exact (SourceDensity.characterRestrict_apply n r (UMH z) y).trans
    (SourceDensity.characterRestrict_apply m r z y).symm

omit [IsAffine A.X.left] [IsAffine B.X.left] [(rationalPoints.map a).range.Normal]
  [(rationalPoints.map b).range.Normal] [mu.IsInvInvariant] in
/-- The normalized coefficient is unchanged by the orbit identification. -/
theorem coefficient_orbitModel (v : smoothOrbitSections m d pi) (x : OM) :
    SourcePacket.coefficientMap hG n r d pi CN hCN muN hsqN (smoothModelChange m n d hsm pi v)
        (orbitModel m n pi a ha b hb hc mu hsq x) =
      SourcePacket.coefficientMap hG m r d pi CM hCM mu hsq v x := by
  obtain ⟨D, rfl⟩ := unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective m.normCharacters pi
    CM hCM mu hsq x
  rw [orbitModel_representative]
  exact coefficient_model hG m n r d hsm pi a ha b hb hc mu hsq v D

omit [IsAffine A.X.left] [IsAffine B.X.left] [(rationalPoints.map a).range.Normal]
  [(rationalPoints.map b).range.Normal] in
/-- The degree-normalized representative form is unchanged by the model. -/
theorem representativeForm_model (D : UnitaryOrbitRepresentative m.normCharacters pi) :
    SourceForm.representativeForm hG n r d pi CN hCN muN hsqN (m.representativeModelEquiv n pi D) =
      SourceForm.representativeForm hG m r d pi CM hCM mu hsq D := by
  unfold SourceForm.representativeForm unitaryOrbitRepresentativeProductForm
  have hM := unitaryOrbitRepresentative_isDiscreteSeries m.normCharacters pi CM hCM mu hsq D
  have : LocallyCompactSpace (parabolic p) := (isClosed_parabolic p).locallyCompactSpace
  exact formalDegreeProductForm_congr
    (formalDegree_model m n a ha b hb hc mu D.val.obj.representation
      (compactOpenCofinal_levi m d) hM
      ((isSquareIntegrable_model_iff m n a ha b hb hc mu _).mp hM) D.val.property.1)

omit [IsAffine A.X.left] [IsAffine B.X.left] [(rationalPoints.map a).range.Normal]
  [(rationalPoints.map b).range.Normal] in
/-- The orbit pairing is unchanged by the orbit identification. -/
theorem pairing_orbitModel (v w : smoothOrbitSections m d pi) (x : OM) :
    SourceForm.pairing hG n r d pi CN hCN muN hsqN (smoothModelChange m n d hsm pi v)
        (smoothModelChange m n d hsm pi w) (orbitModel m n pi a ha b hb hc mu hsq x) =
      SourceForm.pairing hG m r d pi CM hCM mu hsq v w x := by
  obtain ⟨D, rfl⟩ := unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective m.normCharacters pi
    CM hCM mu hsq x
  rw [orbitModel_representative, SourceForm.pairing_representative,
    SourceForm.pairing_representative]
  exact congrArg (fun f => f.inner (v.val D) (w.val D))
    (representativeForm_model hG m n r d pi a ha b hb hc mu hsq D)

/-- **Model independence** of the source character Haar measure, packets and orbit forms. -/
theorem modelSourceComparison :
    ModelSourceComparisonStatement hG m n r d hsm pi a ha b hb hc mu hindexA hindexB hsq q := by
  refine ⟨unitaryCharacterHaar_model m n a ha b hb hindexA hindexB hc, ?_⟩
  intro _ _ _ _ _ _ _ _ v w
  refine ⟨?_, ?_⟩
  · funext g
    change ∫ ω, _ ∂(SourceMeasure.normalizedOrbitMeasure n b hb hindexB muN omegaN) =
      ∫ x, _ ∂(SourceMeasure.normalizedOrbitMeasure m a ha hindexA mu omegaM)
    rw [integral_orbitModel m n pi a ha b hb hc mu hindexA hindexB hsq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [coefficient_orbitModel hG m n r d hsm pi a ha b hb hc mu hsq v x]
    congr 1
    exact orbitDensity_model hG m n r pi a ha b hb hc mu hsq q x
  · unfold SourceForm.weightedOrbitForm
    rw [integral_orbitModel m n pi a ha b hb hc mu hindexA hindexB hsq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [orbitDensity_model hG m n r pi a ha b hb hc mu hsq q x,
      pairing_orbitModel hG m n r d hsm pi a ha b hb hc mu hsq v w x]

end Orbit

end Langlands.HarishChandraSchwartz.RationalSemistandard.SourceModelComparison
