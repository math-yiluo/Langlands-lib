import Langlands.Shimura.PEL.HarrisTaylorCMPointedLevelGroupoid
import Langlands.Shimura.PEL.HarrisTaylorCMWitnessTransport

/-! # The direct-to-successive comparison of pointed groupoid pullbacks -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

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

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

section Composition
variable {Ω : Type} [Field Ω] {S T R : Scheme.{0}}
  [QuasiSeparatedSpace S] [QuasiSeparatedSpace T] [QuasiSeparatedSpace R]
  (b : T ⟶ S) (c : R ⟶ T)
  (p : S ⟶ Spec (.of F)) (q : T ⟶ Spec (.of F)) (v : R ⟶ Spec (.of F))
  (s : Spec (.of Ω) ⟶ S) (r : Spec (.of Ω) ⟶ T) (t : Spec (.of Ω) ⟶ R)
  (hp : b ≫ p = q) (hq : c ≫ q = v)
  (hr : r ≫ b = s) (ht : t ≫ c = r)
  (hs : ∀ Y : Cover S, Finite (Fiber s Y))
  (hrfin : ∀ Y : Cover T, Finite (Fiber r Y))
  (htfin : ∀ Y : Cover R, Finite (Fiber t Y))
  (lieS : LieBaseChangeNaturalityStatement S)
  (lieT : LieBaseChangeNaturalityStatement T)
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
    PositivePullbackDualData D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality b X)
  (dualC : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := T),
    PositivePullbackDualData D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality c X)
  (dualD : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality (c ≫ b) X)
  (addS : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S))
  (addT : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := T))
  (addR : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := R))

local notation "groupoid" => CMLevelGroupoid D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "pullAlong" => cmLevelGroupoidPullbackAlong D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor
set_option quotPrecheck false in
local notation "pullB" => pullAlong b p q s r hp hr hs hrfin lieS huS huT dualB addS addT
set_option quotPrecheck false in
local notation "pullC" => pullAlong c q v r t hq ht hrfin htfin lieT huT huR dualC addT addR
set_option quotPrecheck false in
local notation "pullD" => pullAlong (c ≫ b) p v s t
  ((Category.assoc c b p).trans ((congrArg (fun k => c ≫ k) hp).trans hq))
  ((Category.assoc t c b).symm.trans ((congrArg (fun k => k ≫ b) ht).trans hr))
  hs htfin lieS huS huR dualD addS addR
set_option quotPrecheck false in
local notation "move" => levelDataPointEq D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor huS

/-- The direct-to-successive comparison is a level witness on every representative.
It is obtained from the rational comparison with polarization multiplier one. -/
def cmLevelGroupoidPullbackAlongCompApp (U : HarrisLevel D)
    (X : groupoid p s hs huS addS U) :
    (pullD U).obj X ≅ (pullC U).obj ((pullB U).obj X) := by
  let direct := (pullD U).obj X
  let successive := (pullC U).obj ((pullB U).obj X)
  change direct ≅ successive
  subst q v s r
  let := auxiliaryStarRing D C
  have hd : ∀ Y : Cover S, Finite (Fiber (t ≫ (c ≫ b)) Y) := by
    simpa only [Category.assoc] using hs
  let x := X.obj.representative
  let directData := levelDataBaseChange D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability (c ≫ b) compatibility h t htfin hd htor huS huR dualD U
    (move (Category.assoc t c b) hs hd U x)
  have hdRep : direct.obj.representative = directData := rfl
  let i := levelDataBaseChangeCompIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability b c compatibility h t htfin hrfin hs hd htor huS huT huR
    dualB dualC dualD U x
  have hm := levelDataBaseChange_comp_multiple D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability b c compatibility h t htfin hrfin hs hd htor huS huT huR
    dualB dualC dualD addR U x
  have hl := levelDataBaseChange_comp_witness D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability b c compatibility h t htfin hrfin hs hd htor huS huT huR
    dualB dualC dualD addR U x
  refine (Groupoid.isoEquivHom _ _).symm (ObjectProperty.homMk ?_)
  change PolarizedWeilLevel.LevelWitness (D := A) preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h A
    (D.harrisHodgePELForm C) t htfin htor huR addR (K := (hodgeLevelFunctor D C).obj U)
    ⟨direct.obj.representative⟩ successive.obj
  rw [hdRep]
  exact ⟨i, 1, hm, hl⟩

end Composition

section AdmissibleBases

variable {Ω : Type} [Field Ω]

local notation "Pointed" => AdmissiblePointedBaseCategory D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality (Ω := Ω)
local notation "G" => CMPointedLevelGroupoid D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "pullG" => cmPointedLevelGroupoidPullback D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor
local notation "duals" => pointedPullbackDualData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality

/-- The pointed base change of a representative along a composite identifies with
its successive pointed base changes by the canonical polarized level witness. -/
def cmPointedLevelGroupoidPullbackCompApp {S T R : Pointed}
    (f : T ⟶ S) (g : R ⟶ T) (U : HarrisLevel D) (X : G S U) :
    (pullG (g ≫ f) U).obj X ≅ (pullG g U).obj ((pullG f U).obj X) :=
  cmLevelGroupoidPullbackAlongCompApp D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor f.hom.right.left g.hom.right.left
    S.obj.right.hom T.obj.right.hom R.obj.right.hom S.obj.hom T.obj.hom R.obj.hom
    (Over.w f.hom.right) (Over.w g.hom.right)
    (StructuredArrow.w f.hom) (StructuredArrow.w g.hom)
    S.property.finiteFibers T.property.finiteFibers R.property.finiteFibers
    S.property.lieNaturality T.property.lieNaturality S.property.torsionUnits
    T.property.torsionUnits R.property.torsionUnits (duals f) (duals g) (duals (g ≫ f))
    S.property.pairAdditivity T.property.pairAdditivity R.property.pairAdditivity U X

end AdmissibleBases

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
