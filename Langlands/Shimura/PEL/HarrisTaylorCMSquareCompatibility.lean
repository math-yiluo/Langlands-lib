import Langlands.Shimura.PEL.HarrisTaylorCMConnectedRigidity
import Langlands.Shimura.PEL.HarrisTaylorCMWitnessTransport
import Langlands.Shimura.PEL.PolarizedWeilLevelWitness
import Langlands.AbelianScheme.RationalAlgebraActionSquare

/-! # Pulled-back witnesses of the normalized CM class relation around commuting squares -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

/-- If witnesses compose and invert, uniqueness between the two directly pulled
representatives on the left implies that the two iterated witnesses commute
with the comparisons across the square. -/
private theorem witness_square {X C₀ : Type*} [Category C₀] (obj : X → C₀)
    (W : (x y : X) → (obj x ≅ obj y) → Prop)
    (compose : ∀ {x y z : X} {e : obj x ≅ obj y} {f : obj y ≅ obj z},
      W x y e → W y z f → W x z (e ≪≫ f))
    (inverse : ∀ {x y : X} {e : obj x ≅ obj y}, W x y e → W y x e.symm)
    {xk yk xl yl xka yka xlb ylb : X}
    {cxk : obj xk ≅ obj xka} {cyk : obj yk ≅ obj yka}
    {cxl : obj xl ≅ obj xlb} {cyl : obj yl ≅ obj ylb}
    {rx : obj xk ≅ obj xl} {ry : obj yk ≅ obj yl}
    {ek : obj xka ≅ obj yka} {el : obj xlb ≅ obj ylb}
    (unique : ∀ {e f : obj xk ≅ obj yk}, W xk yk e → W xk yk f → e = f)
    (hxk : W xk xka cxk) (hyk : W yk yka cyk) (hxl : W xl xlb cxl) (hyl : W yl ylb cyl)
    (hx : W xk xl rx) (hy : W yk yl ry) (hk : W xka yka ek) (hl : W xlb ylb el) :
    ek ≪≫ (cyk.symm ≪≫ ry ≪≫ cyl) = (cxk.symm ≪≫ rx ≪≫ cxl) ≪≫ el := by
  have h := unique (compose hxk (compose hk (inverse hyk)))
    (compose hx (compose hxl (compose hl (compose (inverse hyl) (inverse hy)))))
  have h' := congrArg (fun e => cxk.symm ≪≫ (e ≪≫ ry ≪≫ cyl)) h
  simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl] using h'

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


local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

section Witness

variable {Z : Scheme.{0}} [QuasiSeparatedSpace Z]
  {Ω : Type} [Field Ω] (t : Spec (.of Ω) ⟶ Z)
  (ht : ∀ Y : Cover Z, Finite (Fiber t Y))
  (hu : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(Z, ⊤)))
  [∀ k : Index (fun _ => True), IsFinite (mu Z k.val).X.hom]
  [∀ k : Index (fun _ => True), Etale (mu Z k.val).X.hom]
  (additivity : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := Z))

local notation "DataZ" U:max => HarrisLevelData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h t ht htor hu U
local notation "Mult" => PolarizedWeilLevel.Multiple preservation composition unitCoherence
  associativity comparison symmetry stability square universality additivity
local notation "levelTransport" => PolarizedWeilLevel.levelIso preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h A
  (D.harrisHodgePELForm C) t ht htor hu additivity

/-- An isomorphism of rational actions is a witness between two Harris level
representatives if it admits a polarization multiplier and carries the first
level orbit to the second. -/
def isHarrisLevelWitness {U : HarrisLevel D} (x y : DataZ U)
    (e : letI := auxiliaryStarRing D C; x.1.actionObj ≅ y.1.actionObj) : Prop :=
  letI := auxiliaryStarRing D C
  ∃ q : ℚˣ, ∃ he : Mult x.1 y.1 q e,
    levelTransport x.1 y.1 ((hodgeLevelFunctor D C).obj U) q e he x.2 = y.2

local notation "WitnessZ" => isHarrisLevelWitness D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor t ht hu
  additivity

omit [IsCMField F] [IsScalarTower ℚ F A] in
private theorem isHarrisLevelWitness_of_multiplier {U : HarrisLevel D} {x y : DataZ U}
    {e : letI := auxiliaryStarRing D C; x.1.actionObj ≅ y.1.actionObj} (q : ℚˣ)
    (he : letI := auxiliaryStarRing D C
      ∃ he : Mult x.1 y.1 q e,
        levelTransport x.1 y.1 ((hodgeLevelFunctor D C).obj U) q e he x.2 = y.2) :
    WitnessZ x y e := ⟨q, he⟩

omit [IsCMField F] [IsScalarTower ℚ F A] in
private theorem isHarrisLevelWitness_comp {U : HarrisLevel D} {x y v : DataZ U}
    {e : letI := auxiliaryStarRing D C; x.1.actionObj ≅ y.1.actionObj}
    {f : letI := auxiliaryStarRing D C; y.1.actionObj ≅ v.1.actionObj}
    (he : WitnessZ x y e) (hf : WitnessZ y v f) :
    (letI := auxiliaryStarRing D C; WitnessZ x v (e ≪≫ f)) := by
  let := auxiliaryStarRing D C
  obtain ⟨q, hq⟩ := he
  obtain ⟨r, hr⟩ := hf
  exact ⟨q * r, PolarizedWeilLevel.witness_trans preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h A
    (D.harrisHodgePELForm C) t ht htor hu additivity (x := x) (y := y) (z := v) hq hr⟩

omit [IsCMField F] [IsScalarTower ℚ F A] in
private theorem isHarrisLevelWitness_inverse {U : HarrisLevel D} {x y : DataZ U}
    {e : letI := auxiliaryStarRing D C; x.1.actionObj ≅ y.1.actionObj}
    (he : WitnessZ x y e) : (letI := auxiliaryStarRing D C; WitnessZ y x e.symm) := by
  let := auxiliaryStarRing D C
  obtain ⟨q, hq⟩ := he
  exact ⟨q⁻¹, PolarizedWeilLevel.witness_symm preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h A
    (D.harrisHodgePELForm C) t ht htor hu additivity (x := x) (y := y) hq⟩

end Witness

section EqTransport

variable {S Z : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace Z]
  (huS : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  (huZ : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(Z, ⊤)))
  [hμfinS : ∀ k : Index (fun _ => True), IsFinite (mu S k.val).X.hom]
  [hμetS : ∀ k : Index (fun _ => True), Etale (mu S k.val).X.hom]
  [hμfinZ : ∀ k : Index (fun _ => True), IsFinite (mu Z k.val).X.hom]
  [hμetZ : ∀ k : Index (fun _ => True), Etale (mu Z k.val).X.hom]
  (addZ : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := Z))
  (dualOf : ∀ (c : Z ⟶ S) (X : PositivePolarizedAction D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality (S := S)),
    PositivePullbackDualData D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality c X)
  {Ω : Type} [Field Ω] (P : Spec (.of Ω) ⟶ Z)
  (hP : ∀ Y : Cover Z, Finite (Fiber P Y))

omit [IsCMField F] [IsScalarTower ℚ F A] in
include dualityNaturality polarizationStability in
/-- Pullbacks along two equal base maps of representatives related by the point
transport of the equality are related by the transport isomorphism, with
multiplier one. -/
theorem levelDataBaseChange_eq_witness {U : HarrisLevel D} {c c' : Z ⟶ S} (hc : c = c')
    (hPc : ∀ Y : Cover S, Finite (Fiber (P ≫ c) Y))
    (hPc' : ∀ Y : Cover S, Finite (Fiber (P ≫ c') Y))
    (u : HarrisLevelData D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h (P ≫ c) hPc htor huS U)
    (o' : letI := auxiliaryStarRing D C
      (PolarizedWeilLevel.levelTower preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h A
        (D.harrisHodgePELForm C) (P ≫ c') hPc' htor huS u.1).obj ((hodgeLevelFunctor D C).obj U))
    (hu : levelDataPointEq D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h htor huS
      (congrArg (fun d => P ≫ d) hc) hPc hPc' U u = ⟨u.1, o'⟩) :
    letI := auxiliaryStarRing D C
    ∃ he : PolarizedWeilLevel.Multiple preservation composition unitCoherence associativity
        comparison symmetry stability square universality addZ
        (levelDataBaseChange D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability c compatibility h P hP hPc htor huS huZ (dualOf c) U u).1
        (levelDataBaseChange D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability c' compatibility h P hP hPc' htor huS huZ (dualOf c') U
          ⟨u.1, o'⟩).1 1
        (eqToIso (congrArg (fun d => (RationalAlgebraAction.pullback d).obj u.1.actionObj) hc)),
      PolarizedWeilLevel.levelIso preservation composition unitCoherence associativity
          comparison symmetry stability square universality compatibility h A
          (D.harrisHodgePELForm C) P hP htor huZ addZ
          (levelDataBaseChange D C preservation composition unitCoherence associativity
            comparison symmetry stability square universality dualityNaturality
            polarizationStability c compatibility h P hP hPc htor huS huZ (dualOf c) U u).1
          (levelDataBaseChange D C preservation composition unitCoherence associativity
            comparison symmetry stability square universality dualityNaturality
            polarizationStability c' compatibility h P hP hPc' htor huS huZ (dualOf c') U
            ⟨u.1, o'⟩).1
          ((hodgeLevelFunctor D C).obj U) 1
          (eqToIso (congrArg (fun d => (RationalAlgebraAction.pullback d).obj u.1.actionObj) hc))
          he
          (levelDataBaseChange D C preservation composition unitCoherence associativity
            comparison symmetry stability square universality dualityNaturality
            polarizationStability c compatibility h P hP hPc htor huS huZ (dualOf c) U u).2 =
        (levelDataBaseChange D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability c' compatibility h P hP hPc' htor huS huZ (dualOf c') U
          ⟨u.1, o'⟩).2 := by
  let := auxiliaryStarRing D C
  subst hc
  obtain ⟨X, x⟩ := u
  have ho : x = o' := by
    injection hu
  subst ho
  refine ⟨PolarizedWeilLevel.multiple_refl preservation composition unitCoherence
    associativity comparison symmetry stability square universality addZ _, ?_⟩
  exact congrFun (congrArg DFunLike.coe (PolarizedWeilLevel.levelIso_refl preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    compatibility h A (D.harrisHodgePELForm C) P hP htor huZ addZ _ _)) _

local notation "dataAt" c:max hc:max U:max => HarrisLevelData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h
  (P ≫ c) hc htor huS U
local notation "pullAlong" c:max hc:max => levelDataBaseChange D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability c compatibility h P hP hc htor huS huZ (dualOf c)

omit [IsCMField F] [IsScalarTower ℚ F A] in
include dualityNaturality polarizationStability in
/-- The equality comparison is a witness between the pulled-back representatives
when their pointed source representatives are related by point transport. -/
private theorem levelDataBaseChange_eq_witness_of_transport {U : HarrisLevel D}
    {c c' : Z ⟶ S} (hc : c = c')
    (hPc : ∀ Y : Cover S, Finite (Fiber (P ≫ c) Y))
    (hPc' : ∀ Y : Cover S, Finite (Fiber (P ≫ c') Y))
    (u : dataAt c hPc U) (u' : dataAt c' hPc' U)
    (hu : levelDataPointEq D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h htor huS
      (congrArg (fun d => P ≫ d) hc) hPc hPc' U u = u') :
    letI := auxiliaryStarRing D C
    let heq : u.1 = u'.1 := congrArg (fun x : dataAt c' hPc' U => x.1) hu
    let e : (RationalAlgebraAction.pullback c).obj u.1.actionObj ≅
        (RationalAlgebraAction.pullback c').obj u'.1.actionObj := eqToIso
      ((congrArg (fun d => (RationalAlgebraAction.pullback d).obj u.1.actionObj) hc).trans
        (congrArg (fun x => (RationalAlgebraAction.pullback c').obj x.actionObj) heq))
    isHarrisLevelWitness D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h htor P hP huZ addZ
      ((pullAlong c hPc) U u) ((pullAlong c' hPc') U u') e := by
  let := auxiliaryStarRing D C
  subst c'
  subst u'
  refine ⟨1, PolarizedWeilLevel.multiple_refl preservation composition unitCoherence
    associativity comparison symmetry stability square universality addZ _, ?_⟩
  exact congrFun (congrArg DFunLike.coe (PolarizedWeilLevel.levelIso_refl preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    compatibility h A (D.harrisHodgePELForm C) P hP htor huZ addZ _ _)) _

end EqTransport

section Square

variable {S Wk Wl Z : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace Wk]
  [QuasiSeparatedSpace Wl] [ConnectedSpace Z] [IsLocallyNoetherian Z]
  (p : S ⟶ Spec (.of F)) (lieS : LieBaseChangeNaturalityStatement S)
  (lieZ : LieBaseChangeNaturalityStatement Z)
  (huS : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  (huk : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(Wk, ⊤)))
  (hul : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(Wl, ⊤)))
  (huZ : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(Z, ⊤)))
  [∀ k : Index (fun _ => True), IsFinite (mu S k.val).X.hom]
  [∀ k : Index (fun _ => True), Etale (mu S k.val).X.hom]
  [∀ k : Index (fun _ => True), IsFinite (mu Wk k.val).X.hom]
  [∀ k : Index (fun _ => True), Etale (mu Wk k.val).X.hom]
  [∀ k : Index (fun _ => True), IsFinite (mu Wl k.val).X.hom]
  [∀ k : Index (fun _ => True), Etale (mu Wl k.val).X.hom]
  [∀ k : Index (fun _ => True), IsFinite (mu Z k.val).X.hom]
  [∀ k : Index (fun _ => True), Etale (mu Z k.val).X.hom]
  (addk : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := Wk))
  (addl : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := Wl))
  (addZ : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := Z))
  (gk : Wk ⟶ S) (gl : Wl ⟶ S) (a : Z ⟶ Wk) (b : Z ⟶ Wl) (hsq : a ≫ gk = b ≫ gl)
  (dualGk : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality gk X)
  (dualGl : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality gl X)
  (dualA : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := Wk),
    PositivePullbackDualData D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality a X)
  (dualB : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := Wl),
    PositivePullbackDualData D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality b X)
  (dualOf : ∀ (c : Z ⟶ S) (X : PositivePolarizedAction D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality (S := S)),
    PositivePullbackDualData D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality c X)
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Z)
  (hP : ∀ Y : Cover Z, Finite (Fiber (𝟙 _ ≫ z) Y))
  (hPa : ∀ Y : Cover Wk, Finite (Fiber ((𝟙 _ ≫ z) ≫ a) Y))
  (hPb : ∀ Y : Cover Wl, Finite (Fiber ((𝟙 _ ≫ z) ≫ b) Y))
  (hPak : ∀ Y : Cover S, Finite (Fiber (((𝟙 _ ≫ z) ≫ a) ≫ gk) Y))
  (hPbl : ∀ Y : Cover S, Finite (Fiber (((𝟙 _ ≫ z) ≫ b) ≫ gl) Y))
  (hPck : ∀ Y : Cover S, Finite (Fiber ((𝟙 _ ≫ z) ≫ (a ≫ gk)) Y))
  (hPcl : ∀ Y : Cover S, Finite (Fiber ((𝟙 _ ≫ z) ≫ (b ≫ gl)) Y))

local notation "pullK" => levelDataBaseChange D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability gk compatibility h ((𝟙 _ ≫ z) ≫ a) hPa hPak htor huS huk dualGk
local notation "pullL" => levelDataBaseChange D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability gl compatibility h ((𝟙 _ ≫ z) ≫ b) hPb hPbl htor huS hul dualGl
local notation "pullCk" => levelDataBaseChange D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability (a ≫ gk) compatibility h (𝟙 _ ≫ z) hP hPck htor huS huZ
  (dualOf (a ≫ gk))
local notation "moveK" => levelDataPointEq D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor huS
  (Category.assoc (𝟙 _ ≫ z) a gk) hPak hPck
local notation "moveL" => levelDataPointEq D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor huS
  (Category.assoc (𝟙 _ ≫ z) b gl) hPbl hPcl
local notation "moveKL" => levelDataPointEq D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor huS
  (congrArg (fun d => (𝟙 _ ≫ z) ≫ d) hsq) hPck hPcl

include dualityNaturality polarizationStability lieS lieZ huZ addZ dualA dualB dualOf hP hPck
  hPcl in
/-- Two witnesses of the normalized CM class relation on étale pieces, both
obtained from the same representatives on the base, are compatible on every
connected test mapping to both pieces: after pulling back to the test, they
commute with the canonical comparison of the two iterated pullbacks. The proof
compares the two composite witnesses on the test with small-level rigidity. -/
theorem pulledWitness_square_compatible
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0})
    {U : HarrisLevel D}
    (hRigid : CMGeometricCoarseRigidity D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor U)
    (xk yk : HarrisLevelData D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h
      (((𝟙 _ ≫ z) ≫ a) ≫ gk) hPak htor huS U)
    (ol : letI := auxiliaryStarRing D C
      (PolarizedWeilLevel.levelTower preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h A
        (D.harrisHodgePELForm C) (((𝟙 _ ≫ z) ≫ b) ≫ gl) hPbl htor huS xk.1).obj
        ((hodgeLevelFunctor D C).obj U))
    (ol' : letI := auxiliaryStarRing D C
      (PolarizedWeilLevel.levelTower preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h A
        (D.harrisHodgePELForm C) (((𝟙 _ ≫ z) ≫ b) ≫ gl) hPbl htor huS yk.1).obj
        ((hodgeLevelFunctor D C).obj U))
    (hX : PositiveObjectCondition D C hΦ preservation composition unitCoherence
      associativity comparison symmetry stability square universality
      (D.harrisTaylorReflexStructure C p) xk.1)
    (hnX : HarrisNumericalWeilLevel.NumericalObjectCondition D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality L p xk.1)
    (hox : letI := auxiliaryStarRing D C
      moveKL U (moveK U xk) = moveL U ⟨xk.1, ol⟩)
    (hoy : letI := auxiliaryStarRing D C
      moveKL U (moveK U yk) = moveL U ⟨yk.1, ol'⟩)
    (ek : letI := auxiliaryStarRing D C
      (RationalAlgebraAction.pullback gk).obj xk.1.actionObj ≅
        (RationalAlgebraAction.pullback gk).obj yk.1.actionObj)
    (el : letI := auxiliaryStarRing D C
      (RationalAlgebraAction.pullback gl).obj xk.1.actionObj ≅
        (RationalAlgebraAction.pullback gl).obj yk.1.actionObj)
    (hwk : letI := auxiliaryStarRing D C
      ∃ qk : ℚˣ, ∃ he : PolarizedWeilLevel.Multiple preservation composition unitCoherence
          associativity comparison symmetry stability square universality addk
          (pullK U xk).1 (pullK U yk).1 qk ek,
        PolarizedWeilLevel.levelIso preservation composition unitCoherence associativity
          comparison symmetry stability square universality compatibility h A
          (D.harrisHodgePELForm C) ((𝟙 _ ≫ z) ≫ a) hPa htor huk addk
          (pullK U xk).1 (pullK U yk).1 ((hodgeLevelFunctor D C).obj U) qk ek he
          (pullK U xk).2 = (pullK U yk).2)
    (hwl : letI := auxiliaryStarRing D C
      ∃ ql : ℚˣ, ∃ he : PolarizedWeilLevel.Multiple preservation composition unitCoherence
          associativity comparison symmetry stability square universality addl
          (pullL U ⟨xk.1, ol⟩).1 (pullL U ⟨yk.1, ol'⟩).1 ql el,
        PolarizedWeilLevel.levelIso preservation composition unitCoherence associativity
          comparison symmetry stability square universality compatibility h A
          (D.harrisHodgePELForm C) ((𝟙 _ ≫ z) ≫ b) hPb htor hul addl
          (pullL U ⟨xk.1, ol⟩).1 (pullL U ⟨yk.1, ol'⟩).1 ((hodgeLevelFunctor D C).obj U)
          ql el he (pullL U ⟨xk.1, ol⟩).2 = (pullL U ⟨yk.1, ol'⟩).2) :
    letI := auxiliaryStarRing D C
    (RationalAlgebraAction.pullback a).mapIso ek ≪≫
        RationalAlgebraAction.pullbackSquareIso gk gl a b hsq yk.1.actionObj =
      RationalAlgebraAction.pullbackSquareIso gk gl a b hsq xk.1.actionObj ≪≫
        (RationalAlgebraAction.pullback b).mapIso el := by
  let := auxiliaryStarRing D C
  obtain ⟨qk, hek, hlk⟩ := hwk
  obtain ⟨ql, hel, hll⟩ := hwl
  -- Pull the two witnesses back to the connected test.
  have hka := levelDataBaseChange_witness D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability a compatibility h (𝟙 _ ≫ z) hP hPa htor huk huZ
    dualA addk addZ (pullK U xk) (pullK U yk) qk ek hek hlk
  have hlb := levelDataBaseChange_witness D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability b compatibility h (𝟙 _ ≫ z) hP hPb htor hul huZ
    dualB addl addZ (pullL U ⟨xk.1, ol⟩) (pullL U ⟨yk.1, ol'⟩) ql el hel hll
  -- Direct-to-successive comparisons.
  have cxk := levelDataBaseChange_comp_witness D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability gk a compatibility h (𝟙 _ ≫ z) hP hPa hPak hPck htor huS huk huZ
    dualGk dualA (dualOf (a ≫ gk)) addZ U xk
  have cyk := levelDataBaseChange_comp_witness D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability gk a compatibility h (𝟙 _ ≫ z) hP hPa hPak hPck htor huS huk huZ
    dualGk dualA (dualOf (a ≫ gk)) addZ U yk
  have cxl := levelDataBaseChange_comp_witness D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability gl b compatibility h (𝟙 _ ≫ z) hP hPb hPbl hPcl htor huS hul huZ
    dualGl dualB (dualOf (b ≫ gl)) addZ U ⟨xk.1, ol⟩
  have cyl := levelDataBaseChange_comp_witness D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability gl b compatibility h (𝟙 _ ≫ z) hP hPb hPbl hPcl htor huS hul huZ
    dualGl dualB (dualOf (b ≫ gl)) addZ U ⟨yk.1, ol'⟩
  -- Transport along the equality of the two composites.
  have rx := levelDataBaseChange_eq_witness_of_transport D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor huS huZ addZ dualOf (𝟙 _ ≫ z) hP hsq hPck hPcl
    (moveK U xk) (moveL U ⟨xk.1, ol⟩) hox
  have ry := levelDataBaseChange_eq_witness_of_transport D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor huS huZ addZ dualOf (𝟙 _ ≫ z) hP hsq hPck hPcl
    (moveK U yk) (moveL U ⟨yk.1, ol'⟩) hoy
  -- Rigidity on the connected test.
  have hGood := levelDataBaseChange_objectCondition D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability (a ≫ gk) compatibility h (𝟙 _ ≫ z) hP hPck htor
    huS huZ (dualOf (a ≫ gk)) p lieS (moveK U xk) hX
  have hNum := HarrisNumericalWeilLevel.levelDataBaseChange_numericalObjectCondition D C
    preservation composition unitCoherence associativity comparison symmetry stability
    square universality dualityNaturality polarizationStability (a ≫ gk) compatibility h
    (𝟙 _ ≫ z) hP hPck htor huS huZ (dualOf (a ≫ gk)) lieS L p (moveK U xk) hnX
  let Data := HarrisLevelData D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h (𝟙 _ ≫ z) hP htor huZ U
  let Witness := isHarrisLevelWitness D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h htor (𝟙 _ ≫ z)
    hP huZ addZ (U := U)
  let compose {x y v : Data} {e : x.1.actionObj ≅ y.1.actionObj}
      {f : y.1.actionObj ≅ v.1.actionObj} (he : Witness x y e) (hf : Witness y v f) :=
    isHarrisLevelWitness_comp D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h htor (𝟙 _ ≫ z) hP huZ addZ
      (x := x) (y := y) (v := v) (e := e) (f := f) he hf
  let inverse {x y : Data} {e : x.1.actionObj ≅ y.1.actionObj} (he : Witness x y e) :=
    isHarrisLevelWitness_inverse D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h htor (𝟙 _ ≫ z) hP huZ addZ
      (x := x) (y := y) (e := e) he
  let fromMult {x y : Data} {e : x.1.actionObj ≅ y.1.actionObj} (q : ℚˣ) he :=
    isHarrisLevelWitness_of_multiplier D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h htor (𝟙 _ ≫ z) hP huZ addZ
      (x := x) (y := y) (e := e) q he
  have unique {e f : (pullCk U (moveK U xk)).1.actionObj ≅
      (pullCk U (moveK U yk)).1.actionObj}
      (he : Witness (pullCk U (moveK U xk)) (pullCk U (moveK U yk)) e)
      (hf : Witness (pullCk U (moveK U xk)) (pullCk U (moveK U yk)) f) : e = f := by
    obtain ⟨q, he, hle⟩ := he
    obtain ⟨r, hf, hlf⟩ := hf
    exact witness_eq_of_geometricRigidity D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor G0 hRigid ((a ≫ gk) ≫ p) lieZ huZ addZ z hP
      (pullCk U (moveK U xk)) (pullCk U (moveK U yk)) hGood hNum q r e f he hf hle hlf
  let pullCl := levelDataBaseChange D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability (b ≫ gl) compatibility h (𝟙 _ ≫ z) hP hPcl htor huS huZ
    (dualOf (b ≫ gl))
  let pullA := levelDataBaseChange D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability a compatibility h (𝟙 _ ≫ z) hP hPa htor huk huZ dualA
  let pullB := levelDataBaseChange D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability b compatibility h (𝟙 _ ≫ z) hP hPb htor hul huZ dualB
  let compK := levelDataBaseChangeCompIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability gk a compatibility h (𝟙 _ ≫ z) hP hPa hPak hPck htor huS huk huZ
    dualGk dualA (dualOf (a ≫ gk)) U
  let compL := levelDataBaseChangeCompIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability gl b compatibility h (𝟙 _ ≫ z) hP hPb hPbl hPcl htor huS hul huZ
    dualGl dualB (dualOf (b ≫ gl)) U
  have multK := levelDataBaseChange_comp_multiple D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability gk a compatibility h (𝟙 _ ≫ z) hP hPa hPak hPck htor huS huk huZ
    dualGk dualA (dualOf (a ≫ gk)) addZ U
  have multL := levelDataBaseChange_comp_multiple D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability gl b compatibility h (𝟙 _ ≫ z) hP hPb hPbl hPcl htor huS hul huZ
    dualGl dualB (dualOf (b ≫ gl)) addZ U
  exact witness_square (fun (x : Data) => x.1.actionObj) Witness compose inverse
    (xk := pullCk U (moveK U xk)) (yk := pullCk U (moveK U yk))
    (xl := pullCl U (moveL U ⟨xk.1, ol⟩)) (yl := pullCl U (moveL U ⟨yk.1, ol'⟩))
    (xka := pullA U (pullK U xk)) (yka := pullA U (pullK U yk))
    (xlb := pullB U (pullL U ⟨xk.1, ol⟩)) (ylb := pullB U (pullL U ⟨yk.1, ol'⟩))
    (cxk := compK xk)
    (cyk := compK yk)
    (cxl := compL ⟨xk.1, ol⟩)
    (cyl := compL ⟨yk.1, ol'⟩)
    (rx := eqToIso (congrArg (fun c => (RationalAlgebraAction.pullback c).obj xk.1.actionObj) hsq))
    (ry := eqToIso (congrArg (fun c => (RationalAlgebraAction.pullback c).obj yk.1.actionObj) hsq))
    (ek := (RationalAlgebraAction.pullback a).mapIso ek)
    (el := (RationalAlgebraAction.pullback b).mapIso el)
    unique (fromMult 1 ⟨multK xk, cxk⟩) (fromMult 1 ⟨multK yk, cyk⟩)
    (fromMult 1 ⟨multL ⟨xk.1, ol⟩, cxl⟩) (fromMult 1 ⟨multL ⟨yk.1, ol'⟩, cyl⟩)
    rx ry (fromMult qk hka) (fromMult ql hlb)

end Square

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
