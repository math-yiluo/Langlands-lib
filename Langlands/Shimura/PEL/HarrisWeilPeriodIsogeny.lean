import Langlands.Shimura.PEL.HarrisWeilPeriodClasses
import Langlands.AbelianScheme.Tate.ComplexRegularFrameIso

/-! # Rational isogenies from equal classes of Weil-frame periods -/

noncomputable section

open NumberField _root_.Algebra CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL

open Global

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] A)
set_option quotPrecheck false in
local notation "σf" => (σ).baseChange Af
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
set_option quotPrecheck false in
local notation "ρ" => (σf).underlyingUnit
local notation "ψ" => D.harrisHodgePELForm C

open Langlands.AbelianScheme Langlands.AbelianScheme.ComplexExponentialSystem
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme Langlands.Shimura.RegularHodge HarrisRegularPeriod

variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (u : ComplexExponentialSystem) {X Y : AbelianScheme ComplexBase}
  (hX : HasDualScheme X) (geometryX : DualSchemeGeometry X hX)
  (MX : LineBundle ((relativeSpace X.X.hom).obj (dualScheme X hX)))
  (evaluationX : tensorObj (poincareFamily X hX).obj.carrier MX.obj ≅
    structureSheaf ((relativeSpace X.X.hom).obj (dualScheme X hX)))
  (hY : HasDualScheme Y) (geometryY : DualSchemeGeometry Y hY)
  (MY : LineBundle ((relativeSpace Y.X.hom).obj (dualScheme Y hY)))
  (evaluationY : tensorObj (poincareFamily Y hY).obj.carrier MY.obj ≅
    structureSheaf ((relativeSpace Y.X.hom).obj (dualScheme Y hY)))
  (additivity : DualSchemeMapAdditivity preservation stability X Y hX hY)
  (iX : A →ₐ[ℚ] Rationalization.End X) (iY : A →ₐ[ℚ] Rationalization.End Y)
  (h : RationalProfiniteIntegerAdeleComparison)

local notation "P" => (fun _ : ℕ => True)
local notation "DX" => dualAbelianSchemeFromEvaluation X hX geometryX preservation MX
  evaluationX stability composition unitCoherence associativity comparison symmetry
local notation "DY" => dualAbelianSchemeFromEvaluation Y hY geometryY preservation MY
  evaluationY stability composition unitCoherence associativity comparison symmetry
local notation "finiteValueX" => complexPolarizationWeilValue preservation composition
  unitCoherence associativity comparison symmetry stability X (u.obj X) hX geometryX MX
  evaluationX
local notation "finiteValueY" => complexPolarizationWeilValue preservation composition
  unitCoherence associativity comparison symmetry stability Y (u.obj Y) hY geometryY MY
  evaluationY
local notation "FrameX" => Tate.WeilAdelicFrame preservation composition unitCoherence
  associativity comparison symmetry stability hX geometryX MX evaluationX compatibility
local notation "FrameY" => Tate.WeilAdelicFrame preservation composition unitCoherence
  associativity comparison symmetry stability hY geometryY MY evaluationY compatibility
local notation "multiple" => IsRationalDualPullbackMultiple preservation composition
  unitCoherence associativity comparison symmetry stability hX hY geometryX geometryY
  MX evaluationX MY evaluationY additivity

omit [IsScalarTower ℚ F A] in
include square universality in
/-- Converse of `classOf_eq_of_weilFrames`: Weil-frame periods of two
polarized complex actions with the same class at a level `K` come from an
equivariant rational isomorphism `e` with `e^∨ lamY e = q lamX` for a rational
unit `q`, and an element `b` of `K` such that
the second Tate frame is the transport by `e` of the first one after right
multiplication by `b`. Both polarizations describe their finite Weil
pairings through the same exponential sign `ε`. The isomorphism is the
rational isomorphism of the first regular frame, changed by the rational
basis change of the class relation, and the second regular frame; it exists
by the full faithfulness `hR` of the complex torus functor. -/
theorem exists_iso_of_classOf_eq (hR : ComplexTorusFullFaithfulnessStatement)
    (K : Subgroup Gf) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (lamX : X ⟶ DX) (fX : u.RegularPeriodFrame iX)
    (ΩX : ComplexRiemannForm (u.obj X).periodLattice)
    (hBX : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj X).periodLattice),
      finiteValueX lamX n hn x y =
        TateTwist.Divisibility.complexExponentialRoot ε n ^ ΩX.integralForm x y)
    (ηX : FrameX lamX h iX A ψ (𝟙 ComplexBase))
    (lamY : Y ⟶ DY) (fY : u.RegularPeriodFrame iY)
    (ΩY : ComplexRiemannForm (u.obj Y).periodLattice)
    (hBY : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj Y).periodLattice),
      finiteValueY lamY n hn x y =
        TateTwist.Divisibility.complexExponentialRoot ε n ^ ΩY.integralForm x y)
    (ηY : FrameY lamY h iY A ψ (𝟙 ComplexBase))
    (x y : HarrisRegularPeriod D C)
    (hx : IsWeilFramePeriod D C u iX h fX ΩX ηX.1 x)
    (hy : IsWeilFramePeriod D C u iY h fY ΩY ηY.1 y)
    (hxy : classOf D C K x = classOf D C K y) :
    ∃ (e : Rationalization.of X ≅ Rationalization.of Y)
      (_ : ∀ d, Rationalization.comp X X Y (iX d).asHom e.hom =
        Rationalization.comp X Y Y e.hom (iY d).asHom) (q : ℚˣ) (b : Gf),
      b ∈ K ∧ multiple (q : ℚ) e.hom (Rationalization.ofHom lamX)
        (Rationalization.ofHom lamY) ∧
      ∀ z : Bf, ηY.1 z = Tate.rationalHomMap complexTest P e.hom (ηX.1 (z * (ρ b : Bf))) := by
  obtain ⟨g, c, b, -, hb, h₁, h₂, h₃⟩ := (classOf_eq_iff D C K x y).mp hxy
  obtain ⟨fX₁, hfX₁⟩ : ∃ fX₁, fX₁ = u.regularFrameMulRight iX fX g := ⟨_, rfl⟩
  have hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX₁ := by
    apply Complex.algHom_ext
    rw [hfX₁, u.realRegularPeriodHom_mulRight iX fX g]
    rw [hy.2.1, hx.2.1, conjugateHom_I, conjugateHom_I, mul_neg, neg_mul] at h₂
    exact neg_inj.mp h₂
  have hright (d a a' : A) : ψ (a * d) a' = ψ a (a' * σ d) :=
    D.harrisHodgePELForm_right C d a a'
  have hsim := (regularFormTwist_similitude_iff σ ψ hright (D.harrisHodgePELForm_nondegenerate C)
    x.form.unit y.form.unit g c).mpr (congrArg Units.val h₁)
  have hq (a a' : A) : u.normalizedRegularForm iY fY ΩY a a' =
      ((c⁻¹ : ℚˣ) : ℚ) * u.normalizedRegularForm iX fX₁ ΩX a a' := by
    rw [hfX₁, normalizedRegularForm_mulRight, hy.1, hx.1, hsim, Units.val_inv_eq_inv_val,
      ← mul_assoc, inv_mul_cancel₀ c.ne_zero, one_mul]
  have hf := u.regularFrameMap_frameIso iX iY fX₁ fY hR hH
  have hUY : u.periodFrameUnit iY h fY ηY.1 = ρ b * u.periodFrameUnit iX h fX₁ ηX.1 := by
    rw [← hy.2.2, h₃, hx.2.2, hfX₁, u.periodFrameUnit_mulRight iX h fX g, mul_assoc]
    rfl
  refine ⟨u.frameIso iX iY fX₁ fY hR hH, u.frameIso_intertwines iX iY fX₁ fY hR hH, c⁻¹, b, hb,
    isRationalDualPullbackMultiple_of_normalizedForms preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility u hX
      geometryX MX evaluationX hY geometryY MY evaluationY additivity h ε hε lamX ΩX hBX lamY
      ΩY hBY iX iY fX₁ fY _ _ hf _ hq, fun z => ?_⟩
  rw [u.periodFrameUnit_spec iY h fY ηY.1 z, hUY, Units.val_mul, ← mul_assoc]
  conv_lhs => rw [← hf]
  rw [u.adelicRegularPeriodFrame_map iX iY h _ _ fX₁, ← u.periodFrameUnit_spec iX h fX₁ ηX.1]

end Langlands.Shimura.PEL
