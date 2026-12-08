import Langlands.Shimura.PEL.HarrisKottwitzSplitWeilFrame
import Langlands.Shimura.PEL.HarrisKottwitzPrimeFrameOrbit
import Langlands.Shimura.PEL.HarrisKottwitzProductLevelSplit

/-! # Comparing full frame orbits at the product level -/

open CategoryTheory AlgebraicGeometry
open scoped NumberField TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.Shimura.PEL
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    (p : ℕ) [Fact p.Prime] {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  {S : Scheme.{0}} [QuasiSeparatedSpace S] {X : AbelianScheme S}
  (hX : HasDualScheme X) (geometryX : DualSchemeGeometry X hX)
  (MX : LineBundle ((relativeSpace X.X.hom).obj (dualScheme X hX)))
  (evaluationX : tensorObj (poincareFamily X hX).obj.carrier MX.obj ≅
    structureSheaf ((relativeSpace X.X.hom).obj (dualScheme X hX)))
  (compatibility : RelativeFiniteWeilTransitionStatement.{0}) (T : Over S)
  (lam : Hom0 X (dualAbelianSchemeFromEvaluation X hX geometryX preservation MX
    evaluationX stability composition unitCoherence associativity comparison symmetry))
  (i : A →ₐ[ℚ] Rationalization.End X)

local notation "Af" => FiniteAdeles ℚ
local notation "Away" => PrimeToFiniteAdeles p
local notation "FullGroup" => D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ
local notation "splitSource" => adelicTensorPrimeAwayEquiv p A
local notation "splitTate" =>
  GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv X.toGrp T p
local notation "Frame" => AdelicWeilHom0Frame preservation composition unitCoherence
  associativity comparison symmetry stability hX geometryX MX evaluationX compatibility T lam A i A
  (D.harrisHodgePELForm C) h
local notation "factors" => splitWeilHom0Frame p hAway preservation composition unitCoherence
  associativity comparison symmetry stability hX geometryX MX evaluationX compatibility T lam A i A
  (D.harrisHodgePELForm C)
local notation "pointFactors" => fullPointsPrimeAwayEquiv D p

omit [IsCMField K] in
private theorem splitFrame_rightMul (frame frame' : Frame) (g : FullGroup)
    (hg : ∀ x : Af ⊗[ℚ] A, frame'.1 x = frame.1 (x * (g.unop.val.1 : Af ⊗[ℚ] A))) :
    (∀ x : ℚ_[p] ⊗[ℚ] A, (factors frame').1.1.1 x =
      (factors frame).1.1.1 (x * localPointAtPadic D p (pointFactors g).1.unop)) ∧
    (∀ x : Away ⊗[ℚ] A, (factors frame').1.2.1 x =
      (factors frame).1.2.1 (x * ((pointFactors g).2.unop.val.1 : Away ⊗[ℚ] A))) := by
  have hf (x : Af ⊗[ℚ] A) := ((factors frame').2 x).trans
    ((congrArg splitTate (hg x)).trans ((factors frame).2 (x * (g.unop.val.1 : Af ⊗[ℚ] A))).symm)
  simp only [adelicTensorPrimeAwayEquiv_harrisRightMul D p] at hf
  constructor
  · intro x
    have he := congrArg Prod.fst (hf ((splitSource).symm (x, 0)))
    simpa only [LinearEquiv.apply_symm_apply] using he
  · intro x
    have he := congrArg Prod.snd (hf ((splitSource).symm (0, x)))
    simpa only [LinearEquiv.apply_symm_apply] using he

/-- Record the prime lattice image of a full frame and the level orbit of
its away restriction. -/
def fullFrameLocalData (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (U : TameLevel D p) (frame : Frame) :
    Set (Tate.PrimeAdic.Rational X T p) × TameOrbit U (Tate.RationalAway X T p) :=
  let f := factors frame
  ((fun x => f.1.1.1 x) '' (Dat.lattice : Set (ℚ_[p] ⊗[ℚ] A)),
    TameOrbit.mk U (fun x => f.1.2.1 x))

local notation "localData" => fullFrameLocalData D C p hAway preservation composition unitCoherence
  associativity comparison symmetry stability hX geometryX MX evaluationX compatibility T lam i

omit [IsCMField K] in
/-- Two full frames have equal local data exactly when they differ by
precomposition by a product-level operator. -/
theorem fullFrameLocalData_eq_iff {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (U : TameLevel D p) (frame frame' : Frame) :
    localData Dat U frame = localData Dat U frame' ↔
      ∃ g ∈ (Kp.productLevelFunctor.obj U).subgroup,
        ∀ x : Af ⊗[ℚ] A, frame'.1 x = frame.1 (x * (g.unop.val.1 : Af ⊗[ℚ] A)) := by
  let := precomposition (D := D) (p := p) (Tate.RationalAway X T p)
  let := primeTateAlgebraModule p A X T i
  let f := factors frame
  let f' := factors frame'
  have hPrime := primeFrames_same_latticeImage_iff D C p Kp f.1.1 f'.1.1
  have hAwayOrbit := RightOrbit.mk_eq_mk U.subgroup (fun x => f.1.2.1 x) (fun x => f'.1.2.1 x)
  constructor
  · intro he
    have hp := congrArg Prod.fst he
    have ha := congrArg Prod.snd he
    obtain ⟨gp, hgp, hfp⟩ := hPrime.mp hp
    obtain ⟨ga, hga, hfa⟩ := hAwayOrbit.mp ha
    let g := (pointFactors).symm (MulOpposite.op gp, ga)
    have hsplit : pointFactors g = (MulOpposite.op gp, ga) := (pointFactors).apply_symm_apply _
    refine ⟨g, (mem_productLevel_iff D C p Kp U g).mpr ?_, ?_⟩
    · rw [hsplit]
      exact ⟨hgp, hga⟩
    · intro x
      apply LinearEquiv.injective splitTate
      rw [← f'.2 x, ← f.2 (x * (g.unop.val.1 : Af ⊗[ℚ] A)),
        adelicTensorPrimeAwayEquiv_harrisRightMul D p, hsplit]
      apply Prod.ext
      · rw [hfp]
        rfl
      · exact congrFun hfa _
  · rintro ⟨g, hg, hframe⟩
    obtain ⟨hgp, hga⟩ := (mem_productLevel_iff D C p Kp U g).mp hg
    obtain ⟨hp, ha⟩ := splitFrame_rightMul D C p hAway preservation composition unitCoherence
      associativity comparison symmetry stability hX geometryX MX evaluationX
      compatibility T lam i frame frame' g hframe
    apply Prod.ext
    · exact hPrime.mpr ⟨(pointFactors g).1.unop, hgp, by
        apply Subtype.ext
        apply LinearEquiv.ext
        exact hp⟩
    · exact hAwayOrbit.mpr ⟨(pointFactors g).2, hga, funext ha⟩

/-- A tame transporter keeps the prime lattice image and translates the
away frame orbit by its given operator. -/
theorem fullFrameLocalData_translate {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) {U W : TameLevel D p} (f : U ⟶ W)
    (frame frame' : Frame)
    (hframe : ∀ x : Af ⊗[ℚ] A, frame'.1 x =
      frame.1 (x * ((Kp.productLevelFunctor.map f).element.unop.val.1 : Af ⊗[ℚ] A))) :
    localData Dat W frame' =
      ((localData Dat U frame).1, TameOrbit.translate f (localData Dat U frame).2) := by
  obtain ⟨hp, ha⟩ := splitFrame_rightMul D C p hAway preservation composition unitCoherence
    associativity comparison symmetry stability hX geometryX MX evaluationX
    compatibility T lam i frame frame' (Kp.productLevelFunctor.map f).element hframe
  rw [fullPointsPrimeAwayEquiv_map_element] at hp ha
  have hone : localPointAtPadic D p 1 = 1 := by
    simp only [localPointAtPadic, map_one]
    rfl
  apply Prod.ext
  · change (fun x => (factors frame').1.1.1 x) '' (Dat.lattice : Set _) =
      (fun x => (factors frame).1.1.1 x) '' (Dat.lattice : Set _)
    congr 1
    funext x
    simpa only [MulOpposite.unop_one, hone, mul_one] using hp x
  · change TameOrbit.mk W (fun x => (factors frame').1.2.1 x) =
      TameOrbit.translate f (TameOrbit.mk U (fun x => (factors frame).1.2.1 x))
    rw [TameOrbit.translate_mk]
    exact congrArg (TameOrbit.mk W) (funext ha)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
