import Langlands.Shimura.PEL.HarrisCMPrincipalMarkedClass
import Langlands.Shimura.PEL.HarrisCMOrdinaryGlobalAction
import Langlands.Shimura.PEL.HarrisTaylorCMPrincipalNormalSublevel
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentCoproduct
import Langlands.Shimura.PEL.HarrisIntegralCMLevelOrbitCoverDisconnectedTests
import Langlands.AlgebraicGeometry.ProjectiveSpace.TwistOneAmpleProof
import Langlands.AlgebraicGeometry.Picard.QuasiFiniteAmplePullbackProof
import Langlands.AlgebraicGeometry.Picard.AmpleHQuasiProjectiveProof

/-! # Ordinary representation at large principal Harris levels -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard HarrisPolarizedWeilLevel
open Langlands.GroupScheme.Tate (Index)

private theorem overHom_heq_of_left {S : Scheme.{0}} {T T' Y : Over S}
    (e : T = T') {f : T ⟶ Y} {g : T' ⟶ Y} (h : HEq f.left g.left) : HEq f g := by
  cases e
  exact heq_of_eq (Over.OverMorphism.ext (eq_of_heq h))

private def overCompositionHomEquiv {B : Scheme.{0}} (S Z : Over B) (Y : Over S.left) :
    (Z ⟶ Over.mk (Y.hom ≫ S.hom)) ≃ Σ u : Z ⟶ S, Over.mk u.left ⟶ Y where
  toFun f :=
    ⟨Over.homMk (f.left ≫ Y.hom) ((Category.assoc _ _ _).trans (Over.w f)),
      Over.homMk f.left rfl⟩
  invFun x := Over.homMk x.2.left
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun v => v ≫ S.hom) (Over.w x.2)).trans (Over.w x.1)))
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv := by
    rintro ⟨u, v⟩
    have h (w : Z ⟶ S) (hw : w.left = v.left ≫ Y.hom) : w = u :=
      Over.OverMorphism.ext (hw.trans (Over.w v))
    refine Sigma.ext (h _ rfl) ?_
    apply overHom_heq_of_left (congrArg (fun w : Z ⟶ S => Over.mk w.left) (h _ rfl))
    rfl

variable {E F A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
    [Algebra E F] [IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower ℚ E F]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [IsQuadraticExtension ℚ L] [Algebra L F]
    {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L F) τ₀))
    (P : Prerequisites.{0}) (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (h : Global.RationalProfiniteIntegerAdeleComparison) (htor : TorsionFiniteEtaleStatement.{0})
    (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})

local notation "g" => Module.finrank ℚ E * n ^ 2
local notation "component" => componentCMBase D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "componentHom" => componentCMBaseHomTo D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "testPoints" => admissibleTestPoints D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality

variable {d : ℕ} (m : Index (fun _ => True)) (hdpos : 0 < d) (hm : 3 ≤ m.val)
    (M : OrdinaryCMFieldModuliRepresentation F P (Module.finrank ℚ E * n ^ 2) d m.val hdpos hm)
    (R : OrdinaryMarkedActionRepresentation D C P compatibility h M.scheme.hom m
      M.universalDatum dualityNaturality)

local notation "YF" => Over.mk (R.scheme.hom ≫ M.scheme.hom)
local notation "rTest" Z₀:max u:max =>
  (⟨Over.mk (Over.Hom.left u), inferInstanceAs (IsLocallyNoetherian (Z₀).obj.left)⟩ :
    ObjectProperty.FullSubcategory (fun T : Over M.scheme.left => IsLocallyNoetherian T.left))
local notation "DataAt" Z₀:max => PrincipalOrdinaryMarkedData D C P compatibility h
  dualityNaturality m hdpos hm M Z₀

variable (Z : AdmissibleCMBaseCategory D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality)

private def markedDataPointsEquiv : (Z.obj ⟶ YF) ≃ DataAt Z :=
  (overCompositionHomEquiv M.scheme Z.obj R.scheme).trans
    (Equiv.sigmaCongrRight fun u =>
      Equiv.ulift.symm.trans ((R.represents.app (op (rTest Z u))).toEquiv))

local notation "pointEquiv" Z₀:max => markedDataPointsEquiv D C P compatibility h dualityNaturality
  m hdpos hm M R Z₀
local notation "pullData" f:max =>
  principalOrdinaryMarkedDataPullback D C P compatibility h dualityNaturality m hdpos hm M f

omit [IsCMField F] in
private theorem markedDataPointsEquiv_symm_pullback
    {X Y : AdmissibleCMBaseCategory D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality}
    (f : Y ⟶ X) (x : DataAt X) :
    (pointEquiv Y).symm ((pullData f) x) = f.hom ≫ (pointEquiv X).symm x := by
  let φ := principalOrdinaryMarkedTestHom D C P m hdpos hm M f x.1
  apply Over.OverMorphism.ext
  have he := R.represents.inv.naturality_apply φ.op x.2
  exact congrArg
    (fun k : ULift.{0} (Over.mk ((f.hom ≫ x.1).left) ⟶ R.scheme) => k.down.left) he

omit [IsCMField F] in
private theorem markedDataPointsEquiv_pullback
    {X Y : AdmissibleCMBaseCategory D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality}
    (f : Y ⟶ X) (x : X.obj ⟶ YF) :
    (pointEquiv Y) (f.hom ≫ x) = (pullData f) ((pointEquiv X) x) := by
  apply (pointEquiv Y).symm.injective
  exact ((pointEquiv Y).symm_apply_apply _).trans
    ((congrArg (fun q => f.hom ≫ q) ((pointEquiv X).symm_apply_apply x).symm).trans
      (markedDataPointsEquiv_symm_pullback D C P compatibility h dualityNaturality
        m hdpos hm M R f ((pointEquiv X) x)).symm)

variable {U : HarrisLevel D}
    (hU : ((hodgeLevelFunctor D C).obj U).toSubgroup = harrisIntegralAdeleCongruence D C m.val)
    (hStab : ((hodgeLevelFunctor D C).obj U).toSubgroup ≤ harrisIntegralAdeleStabilizer D C)
    (hd : HarrisPrimitiveOrdinaryDegreeUniform D C P compatibility h d)
    (hLarge : (cubicProjectiveDimension (Module.finrank ℚ E * n ^ 2) d + 1) *
      (6 ^ (Module.finrank ℚ E * n ^ 2) * d * Nat.factorial (Module.finrank ℚ E * n ^ 2)) < m.val)

local notation "FamilyAt" Z₀:max => TateNormalizedCMOrdinaryGeometricFamily D C P
  compatibility h htor Z₀ U hStab
local notation "familyEquiv" Z₀:max => principalOrdinaryMarkedFamilyEquiv D C P compatibility h htor
  dualityNaturality m hdpos hm M Z₀ hU hStab hd hLarge

private def connectedPointsEquiv : (Z.obj ⟶ YF) ≃ FamilyAt Z :=
  (pointEquiv Z).trans (familyEquiv Z)

local notation "connectedEquiv" Z₀:max => connectedPointsEquiv D C P compatibility h htor
  dualityNaturality m hdpos hm M R Z₀ hU hStab hd hLarge

private theorem connectedPointsEquiv_pullback
    {X Y : AdmissibleCMBaseCategory D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality}
    (f : Y ⟶ X) (x : X.obj ⟶ YF) :
    (connectedEquiv Y) (f.hom ≫ x) =
      tateNormalizedCMOrdinaryFamilyPullback D C P dualityNaturality P.polarizationBaseChange
        compatibility h htor f U hStab ((connectedEquiv X) x) := by
  exact (congrArg (familyEquiv Y) (markedDataPointsEquiv_pullback D C P compatibility h
    dualityNaturality m hdpos hm M R f x)).trans
      (principalOrdinaryMarkedFamily_pullback D C P compatibility h htor dualityNaturality
        m hdpos hm M hU hStab hd f ((pointEquiv X) x)).symm

section Components

variable (X : ComponentwiseAdmissibleCMBaseCategory D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality)

/-- Maps from a componentwise admissible test glue uniquely from its actual
connected components, by `harrisIntegralCMComponentHomEquiv`. -/
private def componentPointsEquiv (Q : Over (Spec (.of F))) :
    (X.obj ⟶ Q) ≃ (∀ c : _root_.ConnectedComponents X.obj.left, (component X c).obj ⟶ Q) :=
  harrisIntegralCMComponentHomEquiv (T := Over.mk (𝟙 (Spec (.of F))))
    (Over.homMk X.obj.hom (Category.comp_id _)) Q

end Components

local notation "ordinaryPresheaf" => tateNormalizedCMOrdinaryDisconnectedPresheaf D C P
  dualityNaturality P.polarizationBaseChange compatibility h htor U hStab

/-- The finite marked action scheme, composed with ordinary moduli, represents
the original ordinary normalized presheaf on the full test category. -/
def principalOrdinaryMarkedActionRepresents : testPoints YF ≅ ordinaryPresheaf := by
  refine NatIso.ofComponents (fun X => (Equiv.ulift.trans
    ((componentPointsEquiv D C P X.unop YF).trans
      (Equiv.piCongrRight (fun c => connectedEquiv (component X.unop c))))).toIso) ?_
  intro X Y f
  apply ConcreteCategory.hom_ext
  intro q
  funext c
  let k := componentHom f.unop c (componentMap f.unop.hom.left c) rfl
  let u := harrisIntegralCMComponentTestInclusion X.unop.obj (componentMap f.unop.hom.left c)
  let v := harrisIntegralCMComponentTestInclusion Y.unop.obj c
  have hc : v ≫ f.unop.hom = k.hom ≫ u :=
    Over.OverMorphism.ext (componentHomTo_ι f.unop.hom.left c
      (componentMap f.unop.hom.left c) rfl).symm
  have hv : v ≫ f.unop.hom ≫ q.down = k.hom ≫ u ≫ q.down :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun a => a ≫ q.down) hc).trans (Category.assoc _ _ _))
  exact (congrArg (connectedEquiv (component Y.unop c)) hv).trans
    (connectedPointsEquiv_pullback D C P compatibility h htor dualityNaturality
      m hdpos hm M R hU hStab hd hLarge k (u ≫ q.down))

omit [IsCMField F] in
private theorem isHQuasiProjective_markedActionScheme : IsHQuasiProjective (YF).hom := by
  let : IsFinite R.scheme.hom := R.finite
  let : IsImmersion M.embedding := M.isImmersion
  have : IsLocallyNoetherian (ProjectiveSpace F M.dim) :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceToSpec F M.dim)
  have : CompactSpace (ProjectiveSpace F M.dim) :=
    QuasiCompact.compactSpace_of_compactSpace (projectiveSpaceToSpec F M.dim)
  have : IsNoetherian (ProjectiveSpace F M.dim) := {}
  have : TopologicalSpace.NoetherianSpace M.scheme.left :=
    M.embedding.isEmbedding.isInducing.noetherianSpace
  let j := R.scheme.hom ≫ M.embedding
  have hcomp : j ≫ projectiveSpaceToSpec F M.dim = (YF).hom := by
    rw [Category.assoc, M.embedding_comp]
    rfl
  have hfiniteType : LocallyOfFiniteType (YF).hom := hcomp ▸ inferInstance
  obtain ⟨T, -, hT⟩ := projectiveSpaceTwistOneAmple F M.dim
  have hA := quasiFiniteAmplePullback _ _ j T (by dsimp [j]; infer_instance)
    (by dsimp [j]; infer_instance) (by dsimp [j]; infer_instance)
    (by dsimp [j]; infer_instance) hT
  exact ampleHQuasiProjective F _ _ hfiniteType ⟨_, hA⟩

/-- The actual finite action scheme over ordinary moduli is quasi-projective
and represents the original normalized ordinary classes at the principal level. -/
def principalOrdinaryQuasiProjectiveRepresentation (V : SmallCMLevel D)
    (hV : ((hodgeLevelFunctor D C).obj V.obj).toSubgroup =
      harrisIntegralAdeleCongruence D C m.val)
    (hVS : ((hodgeLevelFunctor D C).obj V.obj).toSubgroup ≤ harrisIntegralAdeleStabilizer D C) :
    CMOrdinaryQuasiProjectiveRepresentation D C P dualityNaturality compatibility h htor V hVS := by
  let H := isHQuasiProjective_markedActionScheme D C P compatibility h dualityNaturality
    m hdpos hm M R
  let k := Classical.choose H
  let e := Classical.choose (Classical.choose_spec H)
  obtain ⟨he, -, hc⟩ := Classical.choose_spec (Classical.choose_spec H)
  exact ⟨YF, k, e, he, hc,
    principalOrdinaryMarkedActionRepresents D C P compatibility h htor dualityNaturality
      m hdpos hm M R hV hVS hd hLarge⟩

/-- Eventual ordinary fine moduli gives a single modulus for principal
ordinary Harris representability in the division case. -/
theorem exists_eventualDivisionCMPrincipalOrdinaryRepresentability
    (ordinary : LargeLevelRepresentabilityStatement) :
    ∃ N : ℕ+, DivisionCMPrincipalOrdinaryRepresentabilityStatement
      D C h P dualityNaturality compatibility htor N := by
  have hg : 0 < g := Nat.mul_pos Module.finrank_pos
    (pow_pos (lt_trans Nat.zero_lt_one D.rank_gt_one) 2)
  obtain ⟨d, hdpos, hd⟩ := exists_harrisPrimitiveOrdinaryDegreeUniform D C P compatibility h htor
  obtain ⟨N, hN⟩ := exists_eventualOrdinaryCMFieldModuliRepresentation F P g d hdpos ordinary hg
  let b := (cubicProjectiveDimension g d + 1) * (6 ^ g * d * Nat.factorial g)
  let B := max N (max 3 (b + 1))
  have h3 : 3 ≤ B := (le_max_left 3 (b + 1)).trans (le_max_right N _)
  let M : ℕ+ := ⟨B, (by decide : 0 < 3).trans_le h3⟩
  refine ⟨M, fun hD U k hdiv hU hStab => ?_⟩
  have hB : B ≤ k.val := Nat.le_of_dvd k.property hdiv
  have hm3 : 3 ≤ k.val := h3.trans hB
  have hLarge : b < k.val :=
    ((le_max_right 3 (b + 1)).trans (le_max_right N _)).trans hB
  obtain ⟨S⟩ := hN k.val ((le_max_left N _).trans hB) hm3
  let m : Index (fun _ => True) := ⟨k.val, k.property, trivial⟩
  let Y := ordinaryMarkedActionRepresentation D C P compatibility h S.scheme.hom m
    S.universalDatum dualityNaturality htor ((hodgeLevelFunctor D C).obj U.obj) hU hdpos hD hd
  exact ⟨principalOrdinaryQuasiProjectiveRepresentation D C P compatibility h htor
    dualityNaturality m hdpos hm3 S Y hd hLarge U hU hStab⟩

local notation "normalQuotient" => CMQuasiProjectiveNormalQuotientStatement D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h htor
local notation "liftArtinian" => DivisionCMArtinianLiftingStatement D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h htor
local notation "extendValuation" => DivisionCMDiscreteValuativeExistenceStatement D C P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
  P.universality dualityNaturality P.polarizationBaseChange compatibility h htor

omit [IsScalarTower ℚ E F] in
/-- Principal ordinary representability, normal-quotient descent, and the
two extension criteria together imply division-case representability. -/
theorem divisionCMRepresentabilityStatement_of_largeLevelOrdinary
    (ordinary : LargeLevelRepresentabilityStatement) (quotient : normalQuotient)
    (lift : liftArtinian) (extend : extendValuation) :
    DivisionCMRepresentabilityStatement D C P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
      dualityNaturality P.polarizationBaseChange compatibility h htor := by
  let : IsScalarTower ℚ E F := IsScalarTower.of_algebraMap_eq
    (fun q => (map_ratCast (algebraMap E F) q).symm)
  obtain ⟨N, hPrincipal⟩ :=
    exists_eventualDivisionCMPrincipalOrdinaryRepresentability D C P compatibility h htor
      dualityNaturality ordinary
  have hn := divisionCMNormalSublevelRepresentabilityStatement_of_principalOrdinary D C h P
    dualityNaturality compatibility htor quotient hPrincipal
  exact divisionCMRepresentabilityStatement_of_normalSublevel D C P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange compatibility h htor quotient hn lift extend

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
