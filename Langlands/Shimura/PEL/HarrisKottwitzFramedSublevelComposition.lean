import Langlands.Shimura.PEL.HarrisPolarizedBaseChangeComposition

/-! # Pullback composition on finer Harris level orbits -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option hygiene false

namespace Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open NumberField _root_.Algebra Langlands.AbelianScheme
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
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
  {S T R : Scheme.{0}} (b : T ⟶ S) (c : R ⟶ T)

variable [QuasiSeparatedSpace S] [QuasiSeparatedSpace T] [QuasiSeparatedSpace R]
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  {Ω : Type} [Field Ω] (t : Spec (.of Ω) ⟶ R)
  (ht : ∀ Y : Cover R, Finite (Fiber t Y))
  (htc : ∀ Y : Cover T, Finite (Fiber (t ≫ c) Y))
  (hs : ∀ Y : Cover S, Finite (Fiber ((t ≫ c) ≫ b) Y))
  (hd : ∀ Y : Cover S, Finite (Fiber (t ≫ (c ≫ b)) Y))
  (htor : TorsionFiniteEtaleStatement.{0})
  (huS : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  (huT : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(T, ⊤)))
  (huR : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(R, ⊤)))
  [hμfinS : ∀ k : Index (fun _ => True), IsFinite (mu S k.val).X.hom]
  [hμetS : ∀ k : Index (fun _ => True), Etale (mu S k.val).X.hom]
  [hμfinT : ∀ k : Index (fun _ => True), IsFinite (mu T k.val).X.hom]
  [hμetT : ∀ k : Index (fun _ => True), Etale (mu T k.val).X.hom]
  [hμfinR : ∀ k : Index (fun _ => True), IsFinite (mu R k.val).X.hom]
  [hμetR : ∀ k : Index (fun _ => True), Etale (mu R k.val).X.hom]
  (dualB : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality b X)
  (dualC : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := T),
    PositivePullbackDualData D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality c X)
  (dualD : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality (c ≫ b) X)

local notation "DataS" => HarrisLevelData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h
  ((t ≫ c) ≫ b) hs htor huS
local notation "indexFunctor" => hodgeLevelFunctor D C
local notation "pullB" => levelDataBaseChange D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b compatibility h (t ≫ c) htc hs htor huS huT dualB
local notation "pullC" => levelDataBaseChange D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability c compatibility h t ht htc htor huT huR dualC
local notation "pullD" => levelDataBaseChange D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability (c ≫ b) compatibility h t ht hd htor huS huR dualD
local notation "moveData" => levelDataPointEq D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor huS

local notation "compAction" => levelDataBaseChangeCompIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability b c compatibility h t ht htc hs hd htor
  huS huT huR dualB dualC dualD

variable
  (addR : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := R))

local notation "direct" U:max x:max => (pullD U (moveData (Category.assoc t c b) hs hd U x)).1
local notation "successive" U:max x:max => (pullC U (pullB U x)).1
local notation "towerR" => PolarizedWeilLevel.levelTower preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h A
  (D.harrisHodgePELForm C) t ht htor huR
local notation "multiple" => levelDataBaseChange_comp_multiple D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b c compatibility h t ht htc hs hd htor huS huT huR dualB dualC dualD addR

/-- The direct-to-successive polarized comparison for a coarse representative
acts on finer level structures over the final base. -/
def levelIsoPullbackCompAtSublevel (U V : HarrisLevel D) (x : DataS U) :
    letI := auxiliaryStarRing D C
    (towerR (direct U x)).obj ((indexFunctor).obj V) ≃
      (towerR (successive U x)).obj ((indexFunctor).obj V) :=
  let := auxiliaryStarRing D C
  PolarizedWeilLevel.levelIso preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h A
    (D.harrisHodgePELForm C) t ht htor huR addR (direct U x) (successive U x)
    ((indexFunctor).obj V) 1 (compAction U x) (multiple U x)

local notation "sublevelComp" => levelIsoPullbackCompAtSublevel D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b c compatibility h t ht htc hs hd htor huS huT huR dualB dualC dualD addR

set_option maxHeartbeats 1000000 in
/-- At the finer level the polarized comparison is the geometric Tate
composition comparison. -/
lemma levelIso_pullbackComp_at_sublevel (U V : HarrisLevel D) (x : DataS U)
    (z : letI := auxiliaryStarRing D C
      (towerR (direct U x)).obj ((indexFunctor).obj V)) :
    letI := auxiliaryStarRing D C
    sublevelComp U V x z =
    Tate.weilAdelicLevelBaseChangeComp preservation composition unitCoherence associativity
      comparison symmetry stability x.1.hasDual x.1.geometry x.1.inversePoincare
      x.1.evaluation compatibility x.1.polarization h x.1.actionObj.action A
      (D.harrisHodgePELForm C) b c universality
      (dualB x.1).hasDual (dualB x.1).geometry (dualB x.1).inversePoincare
      (dualB x.1).evaluation
      (dualD x.1).hasDual (dualD x.1).geometry (dualD x.1).inversePoincare
      (dualD x.1).evaluation
      (dualC (pullB U x).1).hasDual (dualC (pullB U x).1).geometry
      (dualC (pullB U x).1).inversePoincare (dualC (pullB U x).1).evaluation
      t ht htor huR ((indexFunctor).obj V).toSubgroup z := by
  let := auxiliaryStarRing D C
  let xd := pullD U (moveData (Category.assoc t c b) hs hd U x)
  let xc := pullC U (pullB U x)
  let := Tate.weilAdelicFrameRightAction preservation composition unitCoherence associativity
    comparison symmetry stability xd.1.hasDual xd.1.geometry xd.1.inversePoincare
    xd.1.evaluation compatibility xd.1.polarization h xd.1.actionObj.action A
    (D.harrisHodgePELForm C) t
  let := Tate.weilAdelicFrameRightAction preservation composition unitCoherence associativity
    comparison symmetry stability xc.1.hasDual xc.1.geometry xc.1.inversePoincare
    xc.1.evaluation compatibility xc.1.polarization h xc.1.actionObj.action A
    (D.harrisHodgePELForm C) t
  apply Subtype.ext
  simp only [levelIsoPullbackCompAtSublevel, PolarizedWeilLevel.levelIso,
    Tate.weilAdelicLevelIsogeny,
    Tate.weilAdelicLevelBaseChangeComp, InvariantOrbit.equiv, Equiv.coe_fn_mk]
  apply RightOrbit.map_congr (G := ScalarExtensionSimilitudes A A (Global.FiniteAdeles ℚ)
    (D.harrisHodgePELForm C))
  · apply Tate.weilAdelicFrameIsogeny_right
  · intro y g
    apply Tate.weilAdelicFrameBaseChangeComp_right
  · intro eta
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    simp only [Tate.weilAdelicFrameIsogeny_apply, levelDataBaseChangeCompIso,
      RationalAlgebraAction.underlyingIso_pullbackCompIso]
    exact (congrFun (congrArg DFunLike.coe (Tate.rationalHomMap_ofHom
      (Over.mk t) (fun _ => True) (baseChangeCompIso b c x.1.actionObj.abelianScheme).hom))
      (eta.1 v) |>.trans
        (Tate.weilAdelicFrameBaseChangeComp_apply preservation composition unitCoherence
          associativity comparison symmetry stability x.1.hasDual x.1.geometry
          x.1.inversePoincare x.1.evaluation compatibility x.1.polarization h
          x.1.actionObj.action A (D.harrisHodgePELForm C) b c universality
          (dualB x.1).hasDual (dualB x.1).geometry (dualB x.1).inversePoincare
          (dualB x.1).evaluation
          (dualD x.1).hasDual (dualD x.1).geometry (dualD x.1).inversePoincare
          (dualD x.1).evaluation
          (dualC (pullB U x).1).hasDual (dualC (pullB U x).1).geometry
          (dualC (pullB U x).1).inversePoincare (dualC (pullB U x).1).evaluation
          t eta v).symm : _)

end Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
