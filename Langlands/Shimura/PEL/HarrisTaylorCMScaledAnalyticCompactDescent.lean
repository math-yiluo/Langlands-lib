import Langlands.Shimura.PEL.HarrisTaylorCMScaledAnalyticCompactCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticCompactCoefficientFunctor
import Langlands.Shimura.PEL.HarrisTaylorCMScaledLambdaComparison
import Langlands.Geometry.Analytic.StrongEtaleSmallIndexComparisonProof

/-! # Descent of scaled analytic compact cohomology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.Global AdelicFunctoriality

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
  (kLocal : Type) [NontriviallyNormedField kLocal] [IsUltrametricDist kLocal]
  [CompleteSpace kLocal] [Algebra F kLocal]

open Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Shimura.Coefficients Langlands.Geometry EtalePullback

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K] (p : Global.FinitePlace ℚ)
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "original" => cmSchemeTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
set_option quotPrecheck false in
local notation "levelSchemes" => (cmScaledLevelForget D p ρ ⋙ original).op
local notation "coefficientRing" => HarrisCoefficientIntegers K p
local notation "coefficients" => cmHarrisScaledCoefficientDiagram D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q existence geometry hRigid p ρ
set_option quotPrecheck false in
local notation "smallIndex" => strongEtaleSmallIndexComparison.{0}

include existence geometry hRigid in
private theorem scaledLevelEtale {X Y : (CMScaledLevel D ρ p)ᵒᵖ} (a : X ⟶ Y) :
    Etale ((levelSchemes).map a).unop :=
  cmSchemeTower_map_etale_of_dominantCriterion D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor existence geometry hRigid
    DominantUnramifiedEtaleProof.dominantUnramifiedEtale q (CMScaledLevel.Hom.hom a.unop)

local notation "levelEtale" => scaledLevelEtale D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q existence geometry hRigid p ρ

include existence geometry hRigid in
private theorem scaledLevelFinite {X Y : (CMScaledLevel D ρ p)ᵒᵖ} (a : X ⟶ Y) :
    IsFinite ((levelSchemes).map a).unop :=
  cmSchemeTower_map_isFinite_of_dominantCriterion D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor existence geometry hRigid
    DominantUnramifiedEtaleProof.dominantUnramifiedEtale q (CMScaledLevel.Hom.hom a.unop)

local notation "levelFinite" => scaledLevelFinite D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q existence geometry hRigid p ρ

local notation "stageSystem" X:max => EtalePullback.CoefficientDiagram.fiber
  (S := levelSchemes) (hS := levelEtale) (coefficients) (op X)
local notation "coefficientMap" a:max => EtalePullback.CoefficientDiagram.fiberMap
  (S := levelSchemes) (hS := levelEtale) (coefficients) a

local notation "fixedSystem" U:max => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p (harrisCoefficientPrime p)
  (harrisCoefficientPrime_ne_zero p) existence geometry (hRigid U)

local notation "stageTransport" => cmHarrisStageTransportMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q existence geometry hRigid p ρ

set_option quotPrecheck false in
local notation "schemeIdentity" U:max => restrictionCongr coefficientRing ((original).map_id U) ≪≫
  restrictionId (ModuleCat.{0} coefficientRing)

private theorem stageSystem_map (X : CMScaledLevel D ρ p) {i j : ℕᵒᵖ} (κ : i ⟶ j) :
    (stageSystem X).map κ = (fixedSystem X.level).map κ := by
  let φ := (original).map (𝟙 X.level)
  let : Etale φ := (levelEtale) (𝟙 (op X))
  have h := cmHarrisTransportSheafMap_id_le D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid p ρ X
    (leOfHom κ.unop) φ rfl ((original).map_id X.level)
  rw [cmHarrisStageTransportMap] at h
  have hκ : (homOfLE (leOfHom κ.unop)).op = κ := rfl
  rw [hκ] at h
  have hf := CoefficientDiagram.fiber_map (S := levelSchemes) (hS := levelEtale)
    coefficients (op X) κ
  change (schemeIdentity X.level).hom.app ((stageSystem X).obj i) ≫ (stageSystem X).map κ = _ at hf
  apply (cancel_epi ((schemeIdentity X.level).hom.app ((stageSystem X).obj i))).mp
  exact hf.trans (h.trans (Category.assoc _ _ _).symm)

/-- The torsion-stage system at a scaled level is the fixed Harris system of its small level. -/
def cmHarrisScaledAnalyticCoefficientSystemIso (X : CMScaledLevel D ρ p) :
    stageSystem X ≅ fixedSystem X.level :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j κ
    simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using
      stageSystem_map D C preservation composition unitCoherence associativity comparison symmetry
        stability square universality dualityNaturality polarizationStability compatibility h htor q
        existence geometry hRigid p ρ X κ)

universe w

variable [HasDerivedCategory.{w} (ModuleCat.{1} (ULift.{1, 0} (HarrisCoefficientIntegers K p)))]

local notation "compactRestriction" => cmFieldAnalyticCompactComplexRestriction D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal
local notation "compactAt" => cmHarrisScaledAnalyticCompactComplex D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ
local notation "compactMap" => cmHarrisScaledAnalyticCompactComplexMap D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal existence geometry hRigid
  p ρ
local notation "compactCoefficients" U:max => cmFieldAnalyticCompactCoefficientFunctor D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q kLocal U smallIndex
  coefficientRing
set_option quotPrecheck false in
local notation "coefficientSystem" U:max =>
  ℕᵒᵖ ⥤ Sheaf ((original).obj U).smallEtaleTopology (ModuleCat.{0} coefficientRing)
set_option quotPrecheck false in
local notation "schemeRestriction" a:max =>
  restriction ((original).map a) (ModuleCat.{0} coefficientRing)

omit [Module.Finite ℚ A] in
set_option maxHeartbeats 3200000 in
private theorem compactRestriction_app_postcompose {V U : SmallCMLevel D} (a : V ⟶ U)
    [hk : Etale ((original).map a)] (hf : IsFinite ((original).map a))
    (M : coefficientSystem U) (N N' : coefficientSystem V)
    (α : M ⋙ schemeRestriction a ⟶ N) (α' : M ⋙ schemeRestriction a ⟶ N')
    (i : ℕᵒᵖ) (b : N.obj i ⟶ N'.obj i) (hb : α'.app i = α.app i ≫ b) :
    (compactRestriction a smallIndex coefficientRing hk hf M N' α').app i =
      (compactRestriction a smallIndex coefficientRing hk hf M N α).app i ≫
        (compactCoefficients V).map b := by
  simp only [cmFieldAnalyticCompactComplexRestriction, CoefficientDiagramRestriction.map,
    cmFieldAnalyticCompactCoefficientFunctor,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj,
    hb, Functor.comp_map, CategoryTheory.Functor.map_comp, Category.assoc]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2200 in
/-- Raising an exponent acts on every compact complex by the power used to scale the
coefficient lattice. The stage objects depend only on the underlying level. -/
theorem cmHarrisScaledAnalyticCompactComplexMap_raise_app (U : SmallCMLevel D) {s t : ℕ}
    (hst : s ≤ t) (i : ℕᵒᵖ) :
    let Y : CMScaledLevel D ρ p := ⟨U, t⟩
    (compactMap (CMScaledLevel.raise D ρ p U hst)).app i =
      (harrisCoefficientPrime p ^ (t - s)) • 𝟙 ((compactAt Y).obj i) := by
  let X : CMScaledLevel D ρ p := ⟨U, s⟩
  let Y : CMScaledLevel D ρ p := ⟨U, t⟩
  let f : X ⟶ Y := CMScaledLevel.raise D ρ p U hst
  let a := (𝟙 U : U ⟶ U)
  let M := stageSystem Y
  let N := stageSystem X
  let c := harrisCoefficientPrime p ^ (t - s)
  let hEt : Etale ((original).map a) := (levelEtale) f.op
  let hFinite : IsFinite ((original).map a) := (levelFinite) f.op
  let : Etale ((original).map a) := hEt
  let α : M ⋙ schemeRestriction a ⟶ M := Functor.whiskerLeft M (schemeIdentity U).hom
  let α' : M ⋙ schemeRestriction a ⟶ N := coefficientMap f.op
  have he : α'.app i = α.app i ≫ (c • 𝟙 (M.obj i)) := by
    have ht := cmHarrisTransportSheafMap_raise D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid p ρ U hst
      (le_refl i.unop) ((original).map a) rfl ((original).map_id U)
    rw [cmHarrisStageTransportMap] at ht
    let β := (restrictionCongr coefficientRing ((original).map_id U)).hom.app (M.obj i)
    let γ := (restrictionId (ModuleCat.{0} coefficientRing)).hom.app (M.obj i)
    change α'.app i = c • (β ≫ γ ≫ (fixedSystem U).map (𝟙 i)) at ht
    have hβ : β ≫ γ ≫ (fixedSystem U).map (𝟙 i) = α.app i :=
      (congrArg (fun b => β ≫ γ ≫ b) ((fixedSystem U).map_id i)).trans
        (congrArg (fun b => β ≫ b) (Category.comp_id γ))
    have ht' := ht.trans (congrArg (fun b => c • b) hβ)
    simpa only [Preadditive.comp_nsmul, Category.comp_id] using ht'
  have ha := compactRestriction_app_postcompose D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal p a hFinite M M N α α' i
    (c • 𝟙 (M.obj i)) he
  have hi := cmFieldAnalyticCompactComplexRestriction_id D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q kLocal smallIndex
    coefficientRing hEt hFinite M
  dsimp only at hi
  change (compactRestriction a smallIndex coefficientRing hEt hFinite M M α) = 𝟙 _ at hi
  rw [hi, NatTrans.id_app, Category.id_comp] at ha
  let F := compactCoefficients U
  change (compactMap f).app i = c • 𝟙 (F.obj (M.obj i))
  exact ha.trans ((Functor.map_nsmul F).trans (congrArg (fun b => c • b) (F.map_id (M.obj i))))

local notation "compactSystems" U:max => cmFieldAnalyticCompactComplexOfFunctor D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q kLocal U smallIndex
  coefficientRing
local notation "fixedCompact" U:max => Functor.obj (compactSystems U) (fixedSystem U)

/-- Identification of the tower's scaled complex with the complex of the fixed Harris system. -/
def cmHarrisScaledAnalyticCompactComplexIso (X : CMScaledLevel D ρ p) :
    compactAt X ≅ fixedCompact X.level :=
  (compactSystems X.level).mapIso (cmHarrisScaledAnalyticCoefficientSystemIso D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid p ρ X)

local notation "compactIso" => cmHarrisScaledAnalyticCompactComplexIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ

private theorem compactIso_hom_app (X : CMScaledLevel D ρ p) (i : ℕᵒᵖ) :
    (compactIso X).hom.app i = 𝟙 ((compactAt X).obj i) :=
  (compactCoefficients X.level).map_id _

private theorem compactIso_inv_app (X : CMScaledLevel D ρ p) (i : ℕᵒᵖ) :
    (compactIso X).inv.app i = 𝟙 ((compactAt X).obj i) :=
  (compactCoefficients X.level).map_id _

private theorem compactIso_conj_raise (U : SmallCMLevel D) {s t : ℕ} (hst : s ≤ t) :
    (compactIso ⟨U, t⟩).inv ≫ compactMap (CMScaledLevel.raise D ρ p U hst) ≫
        (compactIso ⟨U, s⟩).hom =
      (harrisCoefficientPrime p ^ (t - s)) • 𝟙 (fixedCompact U) := by
  apply NatTrans.ext
  funext i
  simp only [NatTrans.comp_app, NatTrans.id_app, NatTrans.app_nsmul,
    compactIso_inv_app, compactIso_hom_app, Category.comp_id]
  exact (Category.id_comp ((compactMap (CMScaledLevel.raise D ρ p U hst)).app i)).trans
    (cmHarrisScaledAnalyticCompactComplexMap_raise_app D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ U hst i)

set_option quotPrecheck false in
local notation "liftedRing" => ULift.{1, 0} coefficientRing

private def compactLambdaFromComplex (l : FinitePlacesAbove K p) (degree : ℕ) :
    (ℕᵒᵖ ⥤ DerivedCategory.Plus (ModuleCat.{1} liftedRing)) ⥤
      ModuleCat.{1} (FiniteCompletion K l.1) :=
  (Functor.whiskeringRight ℕᵒᵖ _ _).obj
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} liftedRing) (degree : ℤ)) ⋙
    lim ⋙ ModuleCat.extendScalars (harrisLiftedCoefficientComponentMap p l)

/-- Compactly supported `λ`-adic cohomology of the Harris coefficients at the fixed small level. -/
def cmHarrisAnalyticLambdaCompactCohomology (U : SmallCMLevel D)
    (l : FinitePlacesAbove K p) (degree : ℕ) : ModuleCat.{1} (FiniteCompletion K l.1) :=
  (compactLambdaFromComplex p l degree).obj (fixedCompact U)

local notation "fixedLambda" l:max d:max => (fun U : SmallCMLevel D =>
  cmHarrisAnalyticLambdaCompactCohomology D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q kLocal existence
  geometry hRigid p ρ U l d)

local notation "scaledLambda" l:max d:max => cmHarrisScaledAnalyticLambdaCompactCohomology D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q kLocal existence
  geometry hRigid p ρ l d

/-- The `λ`-adic cohomology of a scaled level is identified with that of its fixed system. -/
def cmHarrisScaledAnalyticLambdaCompactCohomologyIso (l : FinitePlacesAbove K p) (degree : ℕ)
    (X : CMScaledLevel D ρ p) :
    (scaledLambda l degree).obj (op X) ≅ (fixedLambda l degree) X.level :=
  (compactLambdaFromComplex p l degree).mapIso (compactIso X)

local notation "lambdaIso" => cmHarrisScaledAnalyticLambdaCompactCohomologyIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal existence geometry hRigid
  p ρ

omit [Module.Finite ℚ A] in
private theorem compactLambdaFromComplex_map_nsmul_id (l : FinitePlacesAbove K p)
    (degree : ℕ) (Q : ℕᵒᵖ ⥤ DerivedCategory.Plus (ModuleCat.{1} liftedRing)) (c : ℕ) :
    (compactLambdaFromComplex p l degree).map (c • 𝟙 Q) =
      c • 𝟙 ((compactLambdaFromComplex p l degree).obj Q) := by
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} liftedRing) (degree : ℤ)
  let B : ModuleCat.{1} liftedRing ⥤ ModuleCat.{1} (FiniteCompletion K l.1) :=
    ModuleCat.extendScalars (harrisLiftedCoefficientComponentMap p l)
  have : H.Additive := by
    unfold H DerivedCategory.Plus.homologyFunctor
    infer_instance
  have : B.Additive :=
    (ModuleCat.extendRestrictScalarsAdj (harrisLiftedCoefficientComponentMap p l)).left_adjoint_additive
  let P := (Functor.whiskeringRight ℕᵒᵖ _ _).obj H
  have : P.Additive := inferInstanceAs ((Functor.whiskeringRight ℕᵒᵖ _ _).obj H).Additive
  change B.map (lim.map (P.map (c • 𝟙 Q))) = c • 𝟙 (B.obj (lim.obj (P.obj Q)))
  rw [Functor.map_nsmul (F := P),
    CategoryTheory.Functor.map_id, lim_map_nsmul_id, Functor.map_nsmul (F := B),
    CategoryTheory.Functor.map_id]

/-- On `λ`-adic cohomology the raise map is multiplication by a power of the coefficient prime. -/
theorem cmHarrisScaledAnalyticLambdaCompactCohomology_raise (l : FinitePlacesAbove K p)
    (degree : ℕ) :
    CMScaledTransportRaise D ρ p (FiniteCompletion K l.1) (scaledLambda l degree)
      (fixedLambda l degree) (lambdaIso l degree) := by
  intro U s t hst
  let T := compactLambdaFromComplex p l degree
  let f := CMScaledLevel.raise D ρ p U hst
  change T.map (compactIso ⟨U, t⟩).inv ≫ T.map (compactMap f) ≫
      T.map (compactIso ⟨U, s⟩).hom =
    ((harrisCoefficientPrime p : FiniteCompletion K l.1) ^ (t - s)) • 𝟙 _
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  have hc := compactIso_conj_raise D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q kLocal existence geometry hRigid p ρ U hst
  change T.map ((compactIso ⟨U, t⟩).inv ≫ compactMap f ≫ (compactIso ⟨U, s⟩).hom) = _
  rw [hc]
  exact (compactLambdaFromComplex_map_nsmul_id p l degree _ _).trans (by
    rw [← Nat.cast_smul_eq_nsmul (FiniteCompletion K l.1), Nat.cast_pow]
    rfl)

/-- Raising both exponents of a transporter leaves its map on `λ`-adic cohomology unchanged. -/
theorem cmHarrisScaledAnalyticLambdaCompactCohomology_shift (l : FinitePlacesAbove K p)
    (degree : ℕ) :
    CMScaledTransportShift D ρ p (scaledLambda l degree) (fixedLambda l degree)
      (lambdaIso l degree) := by
  intro X Y f k
  let TX {V U : CMScaledLevel D ρ p} (a : V ⟶ U) :=
    cmScaledTransport D ρ p (scaledLambda l degree) (fixedLambda l degree) (lambdaIso l degree) a
  let xle : X.scale ≤ k + X.scale := Nat.le_add_left _ _
  let yle : Y.scale ≤ k + Y.scale := Nat.le_add_left _ _
  let f' := CMScaledLevel.Hom.shift D ρ p f k
  let rx : X ⟶ ⟨X.level, k + X.scale⟩ := CMScaledLevel.raise D ρ p X.level xle
  let ry : Y ⟶ ⟨Y.level, k + Y.scale⟩ := CMScaledLevel.raise D ρ p Y.level yle
  have hs : rx ≫ f' = f ≫ ry := by
    apply CMScaledLevel.Hom.ext
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hc : TX f' ≫ TX rx = TX ry ≫ TX f :=
    (cmScaledTransport_comp D ρ p _ _ _ rx f').symm.trans
      ((congrArg (fun a => TX a) hs).trans (cmScaledTransport_comp D ρ p _ _ _ f ry))
  have hr := cmHarrisScaledAnalyticLambdaCompactCohomology_raise D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ l degree
  have hx : TX rx = ((harrisCoefficientPrime p : FiniteCompletion K l.1) ^ k) • 𝟙 _ := by
    simpa only [Nat.add_sub_cancel_right] using hr X.level xle
  have hy : TX ry = ((harrisCoefficientPrime p : FiniteCompletion K l.1) ^ k) • 𝟙 _ := by
    simpa only [Nat.add_sub_cancel_right] using hr Y.level yle
  rw [hx, hy, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] at hc
  exact (smul_right_injective _ (pow_ne_zero k (harrisCoefficientPrime_ne_zero_completion p l))) hc

/-- Rational compactly supported analytic cohomology on small CM levels, with each transporter
normalized by the inverse of its lattice scaling factor. -/
def cmHarrisAnalyticLambdaCompactCohomologyTower (l : FinitePlacesAbove K p) (degree : ℕ) :
    (SmallCMLevel D)ᵒᵖ ⥤ ModuleCat.{1} (FiniteCompletion K l.1) :=
  cmScaledDescent D ρ p (harrisCoefficientPrime_ne_zero_completion p l)
    (cmHarrisScaledAnalyticLambdaCompactCohomology_raise D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q kLocal existence geometry
      hRigid p ρ l degree)
    (cmHarrisScaledAnalyticLambdaCompactCohomology_shift D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q kLocal existence geometry
      hRigid p ρ l degree)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
