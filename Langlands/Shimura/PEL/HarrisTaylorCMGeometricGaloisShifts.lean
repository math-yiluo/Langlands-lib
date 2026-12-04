import Langlands.Shimura.PEL.HarrisTaylorCMGeometricGaloisDerivedShiftScalars

/-! # Galois-equivariant normalized finite shifts of CM coefficients -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry
open EtaleInverseImage EtaleGeometricDiagram
open scoped CategoryTheory.Prod

private theorem cmGaloisNatIso_conjugate
    {C₀ D₀ E₀ : Type*} [Category C₀] [Category D₀] [Category E₀]
    (F₀ : C₀ ⥤ D₀) (H₀ : D₀ ⥤ E₀) (G₀ : C₀ ⥤ E₀)
    (I : F₀ ⋙ H₀ ≅ G₀) {X Y : C₀} (f : X ⟶ Y) :
    I.inv.app X ≫ H₀.map (F₀.map f) ≫ I.hom.app Y = G₀.map f := by
  change I.inv.app X ≫ (F₀ ⋙ H₀).map f ≫ I.hom.app Y = _
  rw [I.hom.naturality, ← Category.assoc, I.inv_hom_id_app, Category.id_comp]

/-- Transport a shifted inclusion along a natural isomorphism after applying a functor. -/
private def cmGaloisTransportShift {B C : Type*} [Category B] [Category C]
    {P : ℕᵒᵖ ⥤ B} {Q : ℕᵒᵖ ⥤ C} (L : B ⥤ C) (I : P ⋙ L ≅ Q)
    (k : ℕ) (u : P ⟶ cmGeometricExponentShift k ⋙ P) : Q ⟶ cmGeometricExponentShift k ⋙ Q :=
  I.inv ≫ Functor.whiskerRight u L ≫ Functor.whiskerLeft (cmGeometricExponentShift k) I.hom

/-- The transition to the unshifted diagram commutes with any comparison of diagrams. -/
private theorem cmGaloisShiftReduction_naturality {B : Type*} [Category B]
    {P Q : ℕᵒᵖ ⥤ B} (a : P ⟶ Q) (k : ℕ) :
    Functor.whiskerLeft (cmGeometricExponentShift k) a ≫ cmGeometricExponentReduction Q k =
      cmGeometricExponentReduction P k ≫ a := by
  apply NatTrans.ext
  funext r
  exact (a.naturality (homOfLE (Nat.le_add_right r.unop k)).op).symm

/-- The scalar composite on the unshifted diagram is preserved by additive transport. -/
private theorem cmGaloisTransportShift_inclusion_reduction {B C : Type*}
    [Category B] [Category C] [Preadditive B] [Preadditive C]
    {P : ℕᵒᵖ ⥤ B} {Q : ℕᵒᵖ ⥤ C} (L : B ⥤ C) [L.Additive] (I : P ⋙ L ≅ Q)
    (m k : ℕ) (u : P ⟶ cmGeometricExponentShift k ⋙ P)
    (h : u ≫ cmGeometricExponentReduction P k = powSMul m k P) :
    cmGaloisTransportShift L I k u ≫ cmGeometricExponentReduction Q k = powSMul m k Q := by
  let W := (Functor.whiskeringRight ℕᵒᵖ B C).obj L
  have hI : Functor.whiskerLeft (cmGeometricExponentShift k) I.hom ≫ cmGeometricExponentReduction Q k =
      W.map (cmGeometricExponentReduction P k) ≫ I.hom := cmGaloisShiftReduction_naturality I.hom k
  change (I.inv ≫ W.map u ≫ Functor.whiskerLeft (cmGeometricExponentShift k) I.hom) ≫ _ = _
  rw [Category.assoc, Category.assoc, hI, ← Category.assoc (W.map u), ← W.map_comp, h, map_powSMul]
  rw [← comp_powSMul, ← Category.assoc, I.inv_hom_id, Category.id_comp]

/-- The scalar composite on the shifted diagram is preserved by additive transport. -/
private theorem cmGaloisTransportShift_reduction_inclusion {B C : Type*}
    [Category B] [Category C] [Preadditive B] [Preadditive C]
    {P : ℕᵒᵖ ⥤ B} {Q : ℕᵒᵖ ⥤ C} (L : B ⥤ C) [L.Additive] (I : P ⋙ L ≅ Q)
    (m k : ℕ) (u : P ⟶ cmGeometricExponentShift k ⋙ P)
    (h : cmGeometricExponentReduction P k ≫ u = powSMul m k (cmGeometricExponentShift k ⋙ P)) :
    cmGeometricExponentReduction Q k ≫ cmGaloisTransportShift L I k u =
      powSMul m k (cmGeometricExponentShift k ⋙ Q) := by
  let W := (Functor.whiskeringRight ℕᵒᵖ B C).obj L
  let J := Functor.isoWhiskerLeft (cmGeometricExponentShift k) I
  have hI : cmGeometricExponentReduction Q k ≫ I.inv =
      J.inv ≫ W.map (cmGeometricExponentReduction P k) :=
    (cmGaloisShiftReduction_naturality I.inv k).symm
  change cmGeometricExponentReduction Q k ≫ I.inv ≫ W.map u ≫ J.hom = _
  rw [← Category.assoc (cmGeometricExponentReduction Q k) I.inv, hI, Category.assoc,
    ← Category.assoc (W.map (cmGeometricExponentReduction P k)), ← W.map_comp, h, map_powSMul]
  rw [← comp_powSMul, ← Category.assoc, J.inv_hom_id, Category.id_comp]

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

local notation "geometricSchemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "galoisMap" => cmGeometricGaloisMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable (U : SmallCMLevel D)

local notation "Galois" => (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
local notation "g" σ:max => (galoisMap σ).app U

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "Rcoeff" => HarrisCoefficientIntegers K p
local notation "geometricSystem" => cmHarrisGeometricCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
local notation "coefficientIso" => cmHarrisGeometricCoefficientGaloisIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid

private def cmGaloisShiftIndex (k : ℕ) : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  (show Monotone (fun r : ℕ => r + k) from
    fun _ _ hrs => Nat.add_le_add_right hrs k).functor.op

local notation "shiftInclusion" => cmHarrisGeometricCoefficientShiftInclusion D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "shiftReduction" => cmHarrisGeometricCoefficientShiftReduction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "originalInclusion" => cmHarrisCoefficientShiftInclusion D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid


open EtaleDerivedSections EtaleDerivedGlobalPullback

variable [HasDerivedCategory.{wS}
    (ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U)
        (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K p))]

local notation "RD" => EtaleDerivedSectionsPlus.derivedSections
  ((geometricSchemes).obj U) Rcoeff
local notation "derivedAction" => cmHarrisGeometricGaloisDerivedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "cohomologyAction" => cmHarrisGeometricGaloisCohomologyAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "sectionsAction" => cmHarrisGeometricGaloisSectionsAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

local notation "derivedInclusion" => cmHarrisGeometricGaloisDerivedShiftInclusion D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "derivedReduction" => cmHarrisGeometricGaloisDerivedShiftReduction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

local notation "derivedShiftedAction" => cmHarrisGeometricGaloisDerivedShiftedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

private theorem cmGaloisDerivedInclusion_comm (k : ℕ) (r : ℕᵒᵖ) (σ : Galois) :
    (((derivedAction).obj r).ρ σ).asHom ≫ (RD).map ((shiftInclusion k).app r) =
      (RD).map ((shiftInclusion k).app r) ≫
        (((derivedAction).obj (op (r.unop + k))).ρ σ).asHom :=
  ((derivedInclusion k).app r).comm σ

private theorem cmGaloisDerivedInclusion_naturality (k : ℕ)
    {r s : ℕᵒᵖ} (f : r ⟶ s) :
    ((derivedAction).map f).hom ≫ (RD).map ((shiftInclusion k).app s) =
      (RD).map ((shiftInclusion k).app r) ≫
        ((derivedAction).map ((cmGaloisShiftIndex k).map f)).hom :=
  congrArg Action.Hom.hom ((derivedInclusion k).naturality f)

private def cmGaloisDerivedInclusionComponent (k : ℕ) (r : ℕᵒᵖ) :
    (derivedAction).obj r ⟶ (derivedAction).obj (op (r.unop + k)) where
  hom := ((derivedInclusion k).app r).hom
  comm σ := ((derivedInclusion k).app r).comm σ

local instance cmGaloisDerivedSections_additive : (RD).Additive := by
  dsimp only [EtaleDerivedSectionsPlus.derivedSections, DerivedPlus.derivedComplex]
  infer_instance

local notation "homologyIso" => cmHarrisGeometricGaloisDerivedHomologyIso D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "zeroIso" => cmHarrisGeometricGaloisDerivedZeroIso D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "H" d => cohomology ((geometricSchemes).obj U) Rcoeff d
local notation "Γ" => sections ((geometricSchemes).obj U) Rcoeff

/-- Shift the original ordinary cohomology action by `k` coefficient exponents. -/
def cmHarrisGeometricGaloisCohomologyShiftedAction (d k : ℕ) :
    ℕᵒᵖ ⥤ Action (ModuleCat Rcoeff) Galois :=
  cmGaloisShiftIndex k ⋙ cohomologyAction d

local notation "cohomologyShiftedAction" => cmHarrisGeometricGaloisCohomologyShiftedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

/-- Transport the derived equivariant inclusion through the canonical homology comparison. -/
def cmHarrisGeometricGaloisCohomologyShiftInclusion (d k : ℕ) :
    cohomologyAction d ⟶ cohomologyShiftedAction d k :=
  cmGaloisTransportShift
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat Rcoeff) d).mapAction Galois)
    (homologyIso d) k (derivedInclusion k)

/-- The reverse ordinary cohomology map is the original equivariant reduction. -/
def cmHarrisGeometricGaloisCohomologyShiftReduction (d k : ℕ) :
    cohomologyShiftedAction d k ⟶ cohomologyAction d :=
  cmGeometricExponentReduction (cohomologyAction d) k

/-- Shift the original section action by `k` coefficient exponents. -/
def cmHarrisGeometricGaloisSectionsShiftedAction (k : ℕ) :
    ℕᵒᵖ ⥤ Action (ModuleCat Rcoeff) Galois :=
  cmGaloisShiftIndex k ⋙ sectionsAction

local notation "sectionsShiftedAction" => cmHarrisGeometricGaloisSectionsShiftedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

/-- Transport the derived equivariant inclusion to actual global sections. -/
def cmHarrisGeometricGaloisSectionsShiftInclusion (k : ℕ) :
    sectionsAction ⟶ sectionsShiftedAction k :=
  cmGaloisTransportShift
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat Rcoeff) 0).mapAction Galois)
    zeroIso k (derivedInclusion k)

/-- The reverse section map is the original equivariant reduction. -/
def cmHarrisGeometricGaloisSectionsShiftReduction (k : ℕ) :
    sectionsShiftedAction k ⟶ sectionsAction :=
  cmGeometricExponentReduction sectionsAction k


local notation "cohomologyInclusion" => cmHarrisGeometricGaloisCohomologyShiftInclusion D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "cohomologyReduction" => cmHarrisGeometricGaloisCohomologyShiftReduction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "sectionsInclusion" => cmHarrisGeometricGaloisSectionsShiftInclusion D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "sectionsReduction" => cmHarrisGeometricGaloisSectionsShiftReduction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

/-- The transported equivariant map is ordinary cohomology of exactly the original inclusion. -/
@[simp] theorem cmHarrisGeometricGaloisCohomologyShiftInclusion_app_hom
    (d k : ℕ) (r : ℕᵒᵖ) :
    ((cohomologyInclusion d k).app r).hom = (H d).map ((shiftInclusion k).app r) := by
  change (EtaleDerivedSectionsPlus.homologyNatIso ((geometricSchemes).obj U) Rcoeff d).inv.app
      ((geometricSystem).obj r) ≫
    (DerivedCategory.Plus.homologyFunctor (ModuleCat Rcoeff) d).map
      ((RD).map ((shiftInclusion k).app r)) ≫
    (EtaleDerivedSectionsPlus.homologyNatIso ((geometricSchemes).obj U) Rcoeff d).hom.app
      ((geometricSystem).obj (op (r.unop + k))) = _
  exact cmGaloisNatIso_conjugate (RD)
    (DerivedCategory.Plus.homologyFunctor (ModuleCat Rcoeff) d) (H d)
    (EtaleDerivedSectionsPlus.homologyNatIso ((geometricSchemes).obj U) Rcoeff d)
    ((shiftInclusion k).app r)

/-- The equivariant ordinary reduction is cohomology of the original reduction. -/
@[simp] theorem cmHarrisGeometricGaloisCohomologyShiftReduction_app_hom
    (d k : ℕ) (r : ℕᵒᵖ) :
    ((cohomologyReduction d k).app r).hom = (H d).map ((shiftReduction k).app r) :=
  cmHarrisGeometricGaloisCohomologyAction_map_hom D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid d
    (homOfLE (Nat.le_add_right r.unop k)).op

/-- The transported section map is actual global sections of the original inclusion. -/
@[simp] theorem cmHarrisGeometricGaloisSectionsShiftInclusion_app_hom
    (k : ℕ) (r : ℕᵒᵖ) :
    ((sectionsInclusion k).app r).hom = (Γ).map ((shiftInclusion k).app r) := by
  change (EtaleDerivedSectionsPlus.homologyZeroIso ((geometricSchemes).obj U) Rcoeff).inv.app
      ((geometricSystem).obj r) ≫
    (DerivedCategory.Plus.homologyFunctor (ModuleCat Rcoeff) 0).map
      ((RD).map ((shiftInclusion k).app r)) ≫
    (EtaleDerivedSectionsPlus.homologyZeroIso ((geometricSchemes).obj U) Rcoeff).hom.app
      ((geometricSystem).obj (op (r.unop + k))) = _
  exact cmGaloisNatIso_conjugate (RD)
    (DerivedCategory.Plus.homologyFunctor (ModuleCat Rcoeff) 0) (Γ)
    (EtaleDerivedSectionsPlus.homologyZeroIso ((geometricSchemes).obj U) Rcoeff)
    ((shiftInclusion k).app r)

/-- The equivariant section reduction is actual sections of the original reduction. -/
@[simp] theorem cmHarrisGeometricGaloisSectionsShiftReduction_app_hom
    (k : ℕ) (r : ℕᵒᵖ) :
    ((sectionsReduction k).app r).hom = (Γ).map ((shiftReduction k).app r) :=
  cmHarrisGeometricGaloisSectionsAction_map_hom D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
    (homOfLE (Nat.le_add_right r.unop k)).op

local instance cmGaloisCohomology_additive (d : ℕ) : (H d).Additive :=
  Langlands.AlgebraicGeometry.Modules.CechResolution.rightDerived_additive
    (sections ((geometricSchemes).obj U) Rcoeff) d


/-- The ordinary action-system composite on the original coefficients is `m^k`. -/
theorem cmHarrisGeometricGaloisCohomologyShiftInclusion_reduction (d k : ℕ) :
    cohomologyInclusion d k ≫ cohomologyReduction d k =
      powSMul m k (cohomologyAction d) :=
  cmGaloisTransportShift_inclusion_reduction
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat Rcoeff) d).mapAction Galois)
    (homologyIso d) m k (derivedInclusion k)
    (cmHarrisGeometricGaloisDerivedShiftInclusion_reduction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid k)

/-- The reverse ordinary composite is `m^k` on the shifted action system. -/
theorem cmHarrisGeometricGaloisCohomologyShiftReduction_inclusion (d k : ℕ) :
    cohomologyReduction d k ≫ cohomologyInclusion d k =
      powSMul m k (cohomologyShiftedAction d k) :=
  cmGaloisTransportShift_reduction_inclusion
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat Rcoeff) d).mapAction Galois)
    (homologyIso d) m k (derivedInclusion k)
    (cmHarrisGeometricGaloisDerivedShiftReduction_inclusion D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid k)

/-- Inclusion followed by reduction is `m^k` on the original section action system. -/
theorem cmHarrisGeometricGaloisSectionsShiftInclusion_reduction (k : ℕ) :
    sectionsInclusion k ≫ sectionsReduction k = powSMul m k sectionsAction :=
  cmGaloisTransportShift_inclusion_reduction
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat Rcoeff) 0).mapAction Galois)
    zeroIso m k (derivedInclusion k)
    (cmHarrisGeometricGaloisDerivedShiftInclusion_reduction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid k)

/-- The reverse composite is `m^k` on the shifted section action system. -/
theorem cmHarrisGeometricGaloisSectionsShiftReduction_inclusion (k : ℕ) :
    sectionsReduction k ≫ sectionsInclusion k =
      powSMul m k (sectionsShiftedAction k) :=
  cmGaloisTransportShift_reduction_inclusion
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat Rcoeff) 0).mapAction Galois)
    zeroIso m k (derivedInclusion k)
    (cmHarrisGeometricGaloisDerivedShiftReduction_inclusion D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid k)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
