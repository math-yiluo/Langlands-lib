import Langlands.Shimura.PEL.HarrisTaylorCMNormalReverseGeometric
import Langlands.Shimura.PEL.HarrisTaylorCMGeometricNormalTorsor
import Langlands.AlgebraicGeometry.DominantUnramifiedEtaleProof
import Langlands.Geometry.EtaleTorsorStageTrace

/-! # Trace maps for a normal inclusion of CM levels at the stages -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open EtaleInverseImage EtaleGeometricDiagram EtaleDerivedGlobalPullback
open Langlands.Geometry.EtaleTorsorTrace
open scoped CategoryTheory.Prod

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

local notation "Galois" => (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "geometricSchemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "galoisMap" => cmGeometricGaloisMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K] (p : Global.FinitePlace ℚ)
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "Rcoeff" => HarrisCoefficientIntegers K p

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "ℓ" => harrisCoefficientPrime p
local notation "hℓ" => harrisCoefficientPrime_ne_zero p
local notation "geometricGaloisSchemes" => cmScaledGeometricGaloisSchemes D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ
local notation "galoisCoefficients" => cmHarrisScaledGeometricGaloisCoefficientDiagram D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q p ρ existence
  geometry hRigid
local notation "inclusionArrow" hVU:max s:max e:max he:max k:max =>
  cmScaledGaloisArrow D p ρ (cmScaledInclusion D ρ p hVU s e he) (𝟙 k) (1 : Galois)
local notation "normalArrow" U:max V:max hVU:max e:max he:max g:max k:max =>
  cmScaledGaloisArrow D p ρ (cmScaledNormalInverseArrow D ρ p U V hVU e he g) (𝟙 k)
    (1 : Galois)
local notation "normalTorsor" U:max V:max hVU:max =>
  cmGeometricNormalEtaleAction_of_dominantCriterion D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U V hVU existence geometry
    (hRigid U) DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0}

/-- The scheme map of the arrow of the inclusion `⟨V, s⟩ ⟶ ⟨U, s + e⟩` at a stage is the
geometric tower map of the inclusion. -/
theorem cmScaledGeometricGaloisSchemes_map_inclusion {V U : SmallCMLevel D}
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) (s e : ℕ)
    (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) (k : ℕᵒᵖ) :
    ((geometricGaloisSchemes).map (inclusionArrow hVU s e he k)).unop =
      (geometricSchemes).map (smallCMInclusion D hVU) := by
  change (galoisMap (1 : Galois)).app V ≫ (geometricSchemes).map (smallCMInclusion D hVU) = _
  rw [cmGeometricGaloisMap_app_one, Category.id_comp]

/-- The scheme map of the arrow of the inverse right translation `⟨V, 0⟩ ⟶ ⟨V, e⟩` by `g ∈ U`
at a stage is the geometric tower map of the translation. -/
theorem cmScaledGeometricGaloisSchemes_map_normal (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
    (e : ℕ) (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) (g : U.obj.subgroup)
    (k : ℕᵒᵖ) :
    ((geometricGaloisSchemes).map (normalArrow U V hVU e he g k)).unop =
      (geometricSchemes).map (smallCMNormalInverseArrow D U V hVU g) := by
  change (galoisMap (1 : Galois)).app V ≫
    (geometricSchemes).map (smallCMNormalInverseArrow D U V hVU g) = _
  rw [cmGeometricGaloisMap_app_one, Category.id_comp]

include existence geometry hRigid in
/-- The arithmetic tower map of an inclusion of small CM levels is étale. -/
theorem cmSchemeTower_map_inclusion_etale {V U : SmallCMLevel D}
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) (p : Global.FinitePlace ℚ)
    (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W) :
    Etale ((schemes).map (smallCMInclusion D hVU)) :=
  cmScaledSchemeDiagram_etale D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q existence geometry hRigid p ρ
    (((cmScaledLevelLeast D ρ p (smallCMInclusion D hVU)).op, 𝟙 (op 0)) :
      ((op (⟨U, cmHarrisLatticeExponent D ρ p (smallCMInclusion D hVU)⟩ :
          CMScaledLevel D ρ p), op 0) : (CMScaledLevel D ρ p)ᵒᵖ × ℕᵒᵖ) ⟶
        (op ⟨V, 0⟩, op 0))


omit [Module.Finite ℚ A] in
/-- The projection of the étale torsor of a normal inclusion `V ≤ U` is the geometric tower map
of the inclusion. -/
theorem cmGeometricNormalEtaleAction_proj (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] :
    proj (normalTorsor U V hVU) = (geometricSchemes).map (smallCMInclusion D hVU) :=
  rfl

omit [Module.Finite ℚ A] in
/-- The deck transformation of the class of `g ∈ U` on the étale torsor of a normal inclusion
`V ≤ U` is the geometric tower map of the inverse right translation by `g`. -/
theorem cmGeometricNormalEtaleAction_deck_mk (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
    (g : U.obj.subgroup) :
    deck (normalTorsor U V hVU) (QuotientGroup.mk g : SmallCMResidualGroup D U V) =
      (geometricSchemes).map (smallCMNormalInverseArrow D U V hVU g) :=
  rfl

/-! ## The stagewise maps of morphisms of scaled levels -/

variable [∀ U : SmallCMLevel D, HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U)
        (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K p))]

local notation "scaledCohomologyAction" => cmHarrisScaledGaloisCohomologyAction D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q p ρ existence
  geometry hRigid
local notation "fixedCohomologyAction" U:max => cmHarrisGeometricGaloisCohomologyAction D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U ρ p ℓ hℓ
  existence geometry (hRigid U)
local notation "stageNatIso" => cmHarrisScaledStageNatIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid

/-- The map of a morphism `f : X ⟶ Y` of scaled levels on the inverse systems of Galois actions
on the stage cohomology, read through the identifications at `X` and `Y`. -/
def cmHarrisScaledStageConj (degree : ℕ) {X Y : CMScaledLevel D ρ p} (f : X ⟶ Y) :
    (fixedCohomologyAction Y.level) degree ⟶ (fixedCohomologyAction X.level) degree :=
  (stageNatIso degree Y).inv ≫
    (Functor.curry.obj ((scaledCohomologyAction) degree)).map f.op ≫ (stageNatIso degree X).hom

/-- The defining expression of `cmHarrisScaledStageConj`. -/
theorem cmHarrisScaledStageConj_eq (degree : ℕ) {X Y : CMScaledLevel D ρ p} (f : X ⟶ Y) :
    cmHarrisScaledStageConj D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q p ρ existence geometry hRigid degree f =
      (stageNatIso degree Y).inv ≫
        (Functor.curry.obj ((scaledCohomologyAction) degree)).map f.op ≫
          (stageNatIso degree X).hom :=
  rfl

/-- At the stage `k`, the map of `f` is cohomological pullback along the scheme map of the arrow
`((f, 𝟙), 1)` with the coefficient transition of that arrow. -/
theorem cmHarrisScaledStageConj_app_hom (degree : ℕ) {X Y : CMScaledLevel D ρ p} (f : X ⟶ Y)
    (k : ℕᵒᵖ) :
    ((cmHarrisScaledStageConj D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q p ρ existence geometry hRigid degree
        f).app k).hom =
      cohomologyPullbackWithCoefficients
        ((geometricGaloisSchemes).map (cmScaledGaloisArrow D p ρ f (𝟙 k) (1 : Galois))).unop
        Rcoeff degree ((galoisCoefficients).map (cmScaledGaloisArrow D p ρ f (𝟙 k) (1 : Galois))) :=
  (cmHarrisScaledStageNatIso_conj_app_hom D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q p ρ existence geometry hRigid degree f k).trans
    (cmHarrisScaledGaloisCohomologyAction_map_hom D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ existence geometry hRigid degree _)

/-! ## The trace at a stage -/

/-- Sheaves on the total scheme of the étale torsor of `V ≤ U` are sheaves on the geometric
level of `V`; they have the same derived category. -/
instance (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] :
    HasDerivedCategory.{wS}
      (EtaleDerivedSections.ModuleSheaf (normalTorsor U V hVU).V.left Rcoeff) :=
  inferInstanceAs (HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((geometricSchemes).obj V) Rcoeff))

variable (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
  [Fintype (SmallCMResidualGroup D U V)]

/-- The trace `H^d(X̄_V, W_k) ⟶ H^d(X̄_U, W_k)` at the stage `k` along the étale torsor of the
normal inclusion `V ≤ U`, with the geometric reverse coefficient map of the inclusion
`⟨V, e⟩ ⟶ ⟨U, e + e⟩` for an admissible exponent `e`. -/
def cmHarrisNormalStageTrace (e : ℕ) (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e)
    (degree : ℕ) (k : ℕᵒᵖ) :
    (((fixedCohomologyAction V) degree).obj k).V ⟶ (((fixedCohomologyAction U) degree).obj k).V :=
  haveI := cmSchemeTower_map_inclusion_etale D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid hVU p ρ
  stageTrace (normalTorsor U V hVU) Rcoeff
    (cmGeometricNormalEtaleAction_isFiniteGeometricTorsor_of_dominantCriterion D C
      preservation composition unitCoherence associativity comparison symmetry stability square
      universality dualityNaturality polarizationStability compatibility h htor q U V hVU
      existence geometry (hRigid U) DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0})
    degree (e := (cmScaledGeometricGaloisSchemes_map_inclusion D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q p ρ hVU e e he k).trans
        (cmGeometricNormalEtaleAction_proj D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q existence geometry hRigid U V hVU).symm)
    ((galoisCoefficients).obj ((op (⟨U, e + e⟩ : CMScaledLevel D ρ p), k),
      SingleObj.star Galois))
    (cmHarrisGeometricReverseMap D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q p ρ existence geometry hRigid hVU e e he k.unop)

local notation "stageConj" => cmHarrisScaledStageConj D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
local notation "normalStageTrace" => cmHarrisNormalStageTrace D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
local notation "normalTorsorProp" U:max V:max hVU:max =>
  cmGeometricNormalEtaleAction_isFiniteGeometricTorsor_of_dominantCriterion D C
    preservation composition unitCoherence associativity comparison symmetry stability square
    universality dualityNaturality polarizationStability compatibility h htor q U V hVU
    existence geometry (hRigid U) DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0}

/-- The map of the inclusion `⟨V, e⟩ ⟶ ⟨U, e + e⟩` at a stage followed by the trace is `ℓ ^ e`
times the order of `U / V`. -/
theorem cmHarrisScaledStageConj_inclusion_comp_trace (e : ℕ)
    (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) (degree : ℕ) (k : ℕᵒᵖ) :
    ((stageConj degree (cmScaledInclusion D ρ p hVU e e he)).app k).hom ≫
        normalStageTrace U V hVU e he degree k =
      (ℓ ^ e * Fintype.card (SmallCMResidualGroup D U V)) • 𝟙 _ := by
  obtain ⟨k⟩ := k
  have := cmSchemeTower_map_inclusion_etale D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid hVU p ρ
  rw [cmHarrisScaledStageConj_app_hom]
  exact pullback_stageTrace (normalTorsor U V hVU) Rcoeff (normalTorsorProp U V hVU) degree
    ((cmScaledGeometricGaloisSchemes_map_inclusion D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q p ρ hVU e e he (op k)).trans
        (cmGeometricNormalEtaleAction_proj D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q existence geometry hRigid U V hVU).symm)
    ((galoisCoefficients).obj ((op (⟨U, e + e⟩ : CMScaledLevel D ρ p), op k),
      SingleObj.star Galois))
    ((galoisCoefficients).map (inclusionArrow hVU e e he (op k)))
    (cmHarrisGeometricReverseMap D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q p ρ existence geometry hRigid hVU e e he k) (ℓ ^ e)
    (cmHarrisScaledGeometricGaloisCoefficientDiagram_map_reverse D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry
      hRigid hVU e e he k)

set_option maxRecDepth 8000 in
/-- The trace followed by the map of the inclusion `⟨V, e⟩ ⟶ ⟨U, e + e⟩` at a stage, multiplied
by `ℓ ^ e`, is `ℓ ^ e` times the sum over `U / V` of the maps of the inverse right translations
`⟨V, 0⟩ ⟶ ⟨V, e⟩` by representatives. -/
theorem cmHarrisNormalStageTrace_comp_inclusion (e : ℕ)
    (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) (degree : ℕ) (k : ℕᵒᵖ) :
    (ℓ ^ e) • (normalStageTrace U V hVU e he degree k ≫
        ((stageConj degree (cmScaledInclusion D ρ p hVU e e he)).app k).hom) =
      (ℓ ^ e) • ∑ γ : SmallCMResidualGroup D U V,
        ((stageConj degree (cmScaledNormalInverseArrow D ρ p U V hVU e he γ.out)).app k).hom := by
  obtain ⟨k⟩ := k
  have := cmSchemeTower_map_inclusion_etale D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid hVU p ρ
  have eπ : ((geometricGaloisSchemes).map (inclusionArrow hVU e e he (op k))).unop =
      proj (normalTorsor U V hVU) :=
    (cmScaledGeometricGaloisSchemes_map_inclusion D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q p ρ hVU e e he (op k)).trans
        (cmGeometricNormalEtaleAction_proj D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q existence geometry hRigid U V hVU).symm
  rw [cmHarrisScaledStageConj_app_hom]
  refine (congrArg (fun x => (ℓ ^ e) • x) (stageTrace_pullback (normalTorsor U V hVU) Rcoeff
    (normalTorsorProp U V hVU) degree eπ
    ((galoisCoefficients).obj ((op (⟨U, e + e⟩ : CMScaledLevel D ρ p), op k),
      SingleObj.star Galois))
    ((galoisCoefficients).map (inclusionArrow hVU e e he (op k)))
    (cmHarrisGeometricReverseMap D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q p ρ existence geometry hRigid hVU e e he k))).trans ?_
  dsimp only
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [cmHarrisScaledStageConj_app_hom]
  have eσ : deck (normalTorsor U V hVU) γ =
      ((geometricGaloisSchemes).map (normalArrow U V hVU e he γ.out (op k))).unop := by
    conv_lhs => rw [← QuotientGroup.out_eq' γ]
    exact (cmGeometricNormalEtaleAction_deck_mk D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid U V hVU
      γ.out).trans (cmScaledGeometricGaloisSchemes_map_normal D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q p ρ U V hVU e he γ.out
        (op k)).symm
  have hσ : ((geometricGaloisSchemes).map (normalArrow U V hVU e he γ.out (op k))).unop ≫
      ((geometricGaloisSchemes).map (inclusionArrow hVU e e he (op k))).unop =
      ((geometricGaloisSchemes).map (inclusionArrow hVU e e he (op k))).unop := by
    rw [← eσ, eπ]
    exact deck_comp _ γ
  exact stageTrace_summand_eq (normalTorsor U V hVU) Rcoeff degree eπ
    ((galoisCoefficients).obj ((op (⟨U, e + e⟩ : CMScaledLevel D ρ p), op k),
      SingleObj.star Galois))
    ((galoisCoefficients).map (inclusionArrow hVU e e he (op k)))
    (cmHarrisGeometricReverseMap D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q p ρ existence geometry hRigid hVU e e he k) γ eσ hσ
    ((galoisCoefficients).map (normalArrow U V hVU e he γ.out (op k))) (ℓ ^ e)
    (cmHarrisScaledGeometricGaloisCoefficientDiagram_map_normal D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry
      hRigid U V hVU e he γ.out k hσ)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
