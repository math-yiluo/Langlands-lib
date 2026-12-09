import Langlands.Shimura.PEL.HarrisKottwitzNormalGenericEvaluation
import Langlands.Shimura.LevelColimit

/-! # Common covers for evaluation of the generic normal Harris coefficient -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain IsLocalRing _root_.Algebra Langlands.AbelianScheme
open HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open EtaleInverseImage EtaleGeometricDiagram
open Langlands.Shimura.PEL.HarrisKottwitz

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (ℓ : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ
local notation "m" => harrisCoefficientPrime ℓ
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ
local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "criterion" => DominantUnramifiedEtaleProof.dominantUnramifiedEtale

set_option maxHeartbeats 900000

section FrameCover

variable {T V : SmallCMLevel D} (hTV : T.obj.subgroup ≤ V.obj.subgroup)

/-- The small étale object of the chosen CM tower defined by a level inclusion. -/
def cmHarrisNormalLefschetzFrameCover : ((schemes).obj V).Etale :=
  haveI := cmSchemeTower_map_etale_of_dominantCriterion D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor existence geometry hRigid
    criterion q (smallCMInclusion D hTV)
  Scheme.Etale.mk ((schemes).map (smallCMInclusion D hTV))

local notation "cover" => cmHarrisNormalLefschetzFrameCover D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid

omit [Module.Finite ℚ A] in
/-- Every level inclusion of the chosen tower covers the base for the small étale topology. -/
theorem cmHarrisNormalLefschetzFrameCover_coversTop :
    ((schemes).obj V).smallEtaleTopology.CoversTop (fun _ : Unit => cover hTV) :=
  etale_coversTop_of_surjective (cover hTV)
    (cmSchemeTower_map_surjective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q existence geometry (smallCMInclusion D hTV))

end FrameCover

local notation "cover" => cmHarrisNormalLefschetzFrameCover D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
local notation "datum" => cmHarrisTransportDatum D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid ℓ ρ
local notation "coeffLevel" B:max k:max => cmHarrisCoefficientLevel D ρ ℓ B m hm k
local notation "coeffLevelLe" B:max k:max => cmHarrisCoefficientLevel_le D ρ ℓ B m hm k
local notation "torsor" B:max k:max => cmNormalGeometricTorsor_of_dominantCriterion
  D C preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor B
  (coeffLevel B k) (coeffLevelLe B k) q existence geometry (hRigid B) criterion
local notation "transportLevel" f:max k:max => cmScaledTransportLevel D ℓ ρ f k k
local notation "transportLe" f:max k:max => cmScaledTransportLevel_le D ℓ ρ f k k
local notation "transportCoeffLe" f:max k:max => cmScaledTransportLevel_le_coeff D ℓ ρ f k k
local notation "transportConj" f:max k:max => cmScaledTransportLevel_conj D ℓ ρ f k k
local notation "transport" a:max k:max => datum a (le_refl k) ((schemes).map (a).hom) rfl

section TransportLift

variable {U V T : SmallCMLevel D} {s t : ℕ}
  (f : (⟨V, s⟩ : CMScaledLevel D ρ ℓ) ⟶ ⟨U, t⟩) (k : ℕ)
  (hT : T.obj.subgroup ≤ (transportLevel f k).obj.subgroup)
  {Q : ((schemes).obj V).Etale}
  (b : Q ⟶ cover (hT.trans (transportLe f k)))

/-- A lift to a finer level induces a lift to the transport cover by forgetting the
extra level structure. -/
def cmHarrisTransportFrameLift : Q ⟶ (transport f k).cover.V :=
  b ≫ MorphismProperty.Over.homMk ((schemes).map (smallCMInclusion D hT)) (by
    change (schemes).map (smallCMInclusion D hT) ≫
        (schemes).map (smallCMInclusion D (transportLe f k)) =
      (schemes).map (smallCMInclusion D (hT.trans (transportLe f k)))
    rw [← Functor.map_comp, smallCMInclusion_trans])

local notation "lift" => cmHarrisTransportFrameLift D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ρ ℓ existence geometry hRigid
local notation "sourceMap" => cmNormalTransportToSource D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
  f.hom ((schemes).map f.hom) rfl (coeffLevel U k) (coeffLevelLe U k)
  (transportLevel f k) (transportLe f k) (transportConj f k)

/-- The first coordinate of the induced source lift is the original chart followed
by the transporter restricted to the finer level. -/
@[reassoc]
theorem cmHarrisTransportFrameLift_toSource_fst :
    ((lift f k hT b) ≫ (transport f k).toSource).left ≫
        pullback.fst (torsor U k).val.V.hom ((schemes).map f.hom) =
      b.left ≫ (schemes).map (smallCMTransporterRestrict D f.hom T (coeffLevel U k)
        (fun x hx => (transportConj f k) x (hT hx))) := by
  have := cmScaledTransportLevel_normal D ℓ ρ f k k
  change (b.left ≫ (schemes).map (smallCMInclusion D hT)) ≫ (sourceMap).left ≫ _ = _
  rw [Category.assoc, cmNormalTransportToSource_fst, ← Functor.map_comp]
  congr 2
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  exact one_mul f.hom.hom.element

end TransportLift

variable {U V : SmallCMLevel D} (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e)
  {s t : ℕ} (f : (⟨V, s⟩ : CMScaledLevel D ρ ℓ) ⟶ ⟨U, t⟩) (k : ℕ)

local notation "inc" => cmScaledInclusion D ρ ℓ hVU e e he
local notation "Tforward" => transportLevel f k
local notation "Treverse" => transportLevel (inc) k
local notation "lift" => cmHarrisTransportFrameLift D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ρ ℓ existence geometry hRigid

/-- Intersect the two transport levels with an additional level for a simultaneous frame. -/
def cmHarrisNormalLefschetzFrameLevel (P : SmallCMLevel D) : SmallCMLevel D :=
  ⟨CompactOpenLevel.inf (CompactOpenLevel.inf (Tforward).obj (Treverse).obj) P.obj,
    P.property.mono (fun _ hx => hx.2)⟩

local notation "common" => cmHarrisNormalLefschetzFrameLevel D ρ ℓ hVU e he f k

omit [IsCMField F] [IsScalarTower E F A] in
theorem cmHarrisNormalLefschetzFrameLevel_le_forward (P : SmallCMLevel D) :
    (common P).obj.subgroup ≤ (Tforward).obj.subgroup := fun _ hx => hx.1.1

omit [IsCMField F] [IsScalarTower E F A] in
theorem cmHarrisNormalLefschetzFrameLevel_le_reverse (P : SmallCMLevel D) :
    (common P).obj.subgroup ≤ (Treverse).obj.subgroup := fun _ hx => hx.1.2

omit [IsCMField F] [IsScalarTower E F A] in
theorem cmHarrisNormalLefschetzFrameLevel_le_additional (P : SmallCMLevel D) :
    (common P).obj.subgroup ≤ P.obj.subgroup := fun _ hx => hx.2

/-- A chart lifted to a level below both transport levels has compatible frames for the
two legs of the normal coefficient. The two induced lifts agree in the coefficient
cover of the normal refinement. -/
def cmHarrisNormalLefschetzFrame {T : SmallCMLevel D}
    (hTF : T.obj.subgroup ≤ (Tforward).obj.subgroup)
    (hTR : T.obj.subgroup ≤ (Treverse).obj.subgroup)
    {Q : ((schemes).obj V).Etale}
    (b : Q ⟶ cover (hTF.trans (transportLe f k))) :
    EtaleTransportDatum.CompatibleFrame (transport f k) (transport (inc) k) Q where
  forwardLift := lift f k hTF b
  reverseLift := lift (inc) k hTR b
  intermediate_eq := by
    apply MorphismProperty.Over.Hom.ext
    change (b.left ≫ (schemes).map (smallCMInclusion D hTF)) ≫
        (schemes).map (smallCMInclusion D (transportCoeffLe f k)) =
      (b.left ≫ (schemes).map (smallCMInclusion D hTR)) ≫
        (schemes).map (smallCMInclusion D (transportCoeffLe (inc) k))
    simp only [Category.assoc, ← Functor.map_comp, smallCMInclusion_trans]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
