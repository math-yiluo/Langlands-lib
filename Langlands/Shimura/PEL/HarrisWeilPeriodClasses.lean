import Langlands.Shimura.PEL.HarrisComplexPeriodFrames
import Langlands.AbelianScheme.Tate.ComplexRegularFrameChange

/-! # Classes of regular periods of Weil-framed complex actions -/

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

namespace HarrisRegularPeriod

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- Right multiplication by a finite-adelic similitude multiplies the
finite-adelic extension of the reference form by the multiplier. -/
theorem baseChange_mul_similitude (b : Gf) (z z' : Bf) :
    (ψ).baseChange Af (z * (ρ b : Bf)) (z' * (ρ b : Bf)) =
      (AlgebraInvolution.Points.multiplier σ Af b : Af) * (ψ).baseChange Af z z' := by
  have hb : ρ b * (σf).units (ρ b) =
      AlgebraInvolution.scalarUnits (AlgebraInvolution.Points.multiplier σ Af b) :=
    ((σf).mem_similitudes_iff_units _).mp b.property
  have hb' : (ρ b : Bf) * σf (ρ b : Bf) =
      algebraMap Af Bf (AlgebraInvolution.Points.multiplier σ Af b : Af) :=
    congrArg Units.val hb
  change D.harrisHodgePELFormBaseChange C Af _ _ =
    _ * D.harrisHodgePELFormBaseChange C Af _ _
  rw [D.harrisHodgePELFormBaseChange_right C Af, mul_assoc, hb', ← Algebra.commutes,
    ← Algebra.smul_def, map_smul, smul_eq_mul]

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- Two rational forms whose finite-adelic extensions become unit multiples
of the reference form after right multiplication by units differing on the
left by a finite-adelic similitude are rational multiples of each other. -/
theorem exists_rat_of_frameForms (M N : LinearMap.BilinForm ℚ A) (U : Bfˣ) (b : Gf)
    (cM cN : Afˣ)
    (hM : ∀ z z' : Bf, M.baseChange Af (z * (U : Bf)) (z' * (U : Bf)) =
      (cM : Af) * (ψ).baseChange Af z z')
    (hN : ∀ z z' : Bf, N.baseChange Af (z * ((ρ b : Bf) * (U : Bf)))
        (z' * ((ρ b : Bf) * (U : Bf))) = (cN : Af) * (ψ).baseChange Af z z') :
    ∃ r : ℚ, ∀ a a' : A, N a a' = r * M a a' := by
  let μ : Af := (AlgebraInvolution.Points.multiplier σ Af b : Af)
  have key (z z' : Bf) : (cM : Af) * μ *
      N.baseChange Af (z * ((ρ b : Bf) * (U : Bf))) (z' * ((ρ b : Bf) * (U : Bf))) =
        (cN : Af) * M.baseChange Af (z * ((ρ b : Bf) * (U : Bf)))
          (z' * ((ρ b : Bf) * (U : Bf))) := by
    rw [hN, ← mul_assoc z, ← mul_assoc z', hM, baseChange_mul_similitude D C b]
    ring
  have hv (v : Bf) : v * (((ρ b * U)⁻¹ : Bfˣ) : Bf) * ((ρ b : Bf) * (U : Bf)) = v := by
    rw [mul_assoc, ← Units.val_mul, Units.inv_mul]
    exact mul_one v
  have hprop (v v' : Bf) :
      (cM : Af) * μ * N.baseChange Af v v' = (cN : Af) * M.baseChange Af v v' := by
    have := key (v * (((ρ b * U)⁻¹ : Bfˣ) : Bf)) (v' * (((ρ b * U)⁻¹ : Bfˣ) : Bf))
    rwa [hv, hv] at this
  have hrat (a a' : A) : (cM : Af) * μ * algebraMap ℚ Af (N a a') =
      (cN : Af) * algebraMap ℚ Af (M a a') := by
    have := hprop ((1 : Af) ⊗ₜ[ℚ] a) ((1 : Af) ⊗ₜ[ℚ] a')
    simpa only [LinearMap.BilinForm.baseChange_tmul, mul_one,
      Algebra.algebraMap_eq_smul_one] using this
  have hκ : IsUnit ((cM : Af) * μ) :=
    cM.isUnit.mul (AlgebraInvolution.Points.multiplier σ Af b).isUnit
  by_cases h0 : ∀ a a' : A, M a a' = 0
  · refine ⟨0, fun a a' => ?_⟩
    have h1 := hrat a a'
    rw [h0, map_zero, mul_zero] at h1
    rw [zero_mul]
    exact finiteAdeles_algebraMap_injective
      ((hκ.mul_right_eq_zero.mp h1).trans (map_zero _).symm)
  · push Not at h0
    obtain ⟨a₀, a₀', h₀⟩ := h0
    refine ⟨N a₀ a₀' / M a₀ a₀', fun a a' => ?_⟩
    have h3 : (cM : Af) * μ *
        algebraMap ℚ Af (N a a' * M a₀ a₀' - N a₀ a₀' * M a a') = 0 := by
      rw [map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, ← mul_assoc, hrat, hrat]
      ring
    have h4 : N a a' * M a₀ a₀' - N a₀ a₀' * M a a' = 0 :=
      finiteAdeles_algebraMap_injective ((hκ.mul_right_eq_zero.mp h3).trans (map_zero _).symm)
    rw [div_mul_eq_mul_div, eq_div_iff h₀]
    linarith

omit [Module.Finite ℚ A] in
/-- A rational multiple of a form which is positive against a real complex
structure, and which is itself positive against it, is a positive multiple. -/
theorem rat_pos_of_positive (M N : LinearMap.BilinForm ℚ A) (r : ℚ)
    (hr : ∀ a a' : A, N a a' = r * M a a') (J v : B)
    (hM : 0 < M.baseChange ℝ v (v * J)) (hN : 0 < N.baseChange ℝ v (v * J)) : 0 < r := by
  have hNM (x y : B) : N.baseChange ℝ x y = (r : ℝ) * M.baseChange ℝ x y := by
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, mul_add]
    | tmul s a =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [map_add, hy, hz, mul_add]
      | tmul t a' =>
        rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, hr,
          Rat.smul_def, Rat.smul_def, Rat.cast_mul, mul_assoc]
  rw [hNM] at hN
  have : (0 : ℝ) < r := by
    by_contra hle
    push Not at hle
    nlinarith
  exact_mod_cast this

omit [IsScalarTower ℚ F A] in
/-- Two regular periods have the same class when the twist units differ by
a rational change of basis `g` and a positive rational scalar, the complex
structures by conjugation with `g`, and the finite frames by `g` and a
level element. -/
theorem classOf_eq_of_formMultiple (K : Subgroup Gf) (x y : HarrisRegularPeriod D C)
    (g : Aˣ) (r : ℚ) (hr : 0 < r) (b : Gf) (hb : b ∈ K)
    (hform : ∀ a a' : A, regularFormTwist ψ y.form.unit a a' =
      r * regularFormTwist ψ x.form.unit (a * (g : A)) (a' * (g : A)))
    (hhodge : y.hodge.hom Complex.I = (regularUnitDiagonal ℝ g : B) * x.hodge.hom Complex.I *
      (↑(regularUnitDiagonal ℝ g)⁻¹ : B))
    (hframe : y.frame = ρ b * x.frame * (regularUnitDiagonal Af g)⁻¹) :
    classOf D C K x = classOf D C K y := by
  let c : ℚˣ := Units.mk0 r⁻¹ (inv_ne_zero hr.ne')
  refine (classOf_eq_iff D C K x y).mpr ⟨g, c, b, inv_pos.mpr hr, hb, ?_, hhodge, hframe⟩
  have hright (d a a' : A) : ψ (a * d) a' = ψ a (a' * σ d) :=
    D.harrisHodgePELForm_right C d a a'
  have hsim := (regularFormTwist_similitude_iff σ ψ hright (D.harrisHodgePELForm_nondegenerate C)
    x.form.unit y.form.unit g c).mp (fun a a' => by
      rw [hform, Units.val_mk0, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul])
  exact Units.ext hsim

end HarrisRegularPeriod

section Weil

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

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- A regular period is the period of a rational regular frame `f`, a
Riemann form `Ω` and a finite-adelic Tate frame `η` when its twist unit
describes the normalized period form, its complex structure is the
conjugated period complex structure, and its finite frame is the frame unit
of `η` relative to `f`. -/
def IsWeilFramePeriod (f : u.RegularPeriodFrame iX)
    (Ω : ComplexRiemannForm (u.obj X).periodLattice)
    (η : letI := scalarExtensionAlgebraModule A A Af
      Tate.AdelicFrame X h iX (Af ⊗[ℚ] A) (𝟙 ComplexBase))
    (x : HarrisRegularPeriod D C) : Prop :=
  u.normalizedRegularForm iX f Ω = regularFormTwist ψ x.form.unit ∧
    x.hodge.hom = conjugateHom (u.realRegularPeriodHom iX f) ∧
    x.frame = u.periodFrameUnit iX h f η

omit [IsScalarTower ℚ F A] in
/-- Weil-frame periods of two polarized complex actions related by an
equivariant rational isomorphism `e` have the same class at a level `K`,
when the second Tate frame is the transport by `e` of the first one after
right multiplication by an element of `K`. The regular frames, Riemann
forms and polarizations are arbitrary: the frame change is a rational
basis change, and the two normalized forms are rational multiples of each
other, positive multiples because both are positive for the same complex
structure. -/
theorem classOf_eq_of_weilFrames (K : Subgroup Gf)
    (εX : ℤ) (hεX : εX = 1 ∨ εX = -1) (lamX : X ⟶ DX) (fX : u.RegularPeriodFrame iX)
    (ΩX : ComplexRiemannForm (u.obj X).periodLattice)
    (hBX : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj X).periodLattice),
      finiteValueX lamX n hn x y =
        TateTwist.Divisibility.complexExponentialRoot εX n ^ ΩX.integralForm x y)
    (ηX : FrameX lamX h iX A ψ (𝟙 ComplexBase))
    (εY : ℤ) (hεY : εY = 1 ∨ εY = -1) (lamY : Y ⟶ DY) (fY : u.RegularPeriodFrame iY)
    (ΩY : ComplexRiemannForm (u.obj Y).periodLattice)
    (hBY : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj Y).periodLattice),
      finiteValueY lamY n hn x y =
        TateTwist.Divisibility.complexExponentialRoot εY n ^ ΩY.integralForm x y)
    (ηY : FrameY lamY h iY A ψ (𝟙 ComplexBase))
    (e : Rationalization.of X ≅ Rationalization.of Y)
    (he : ∀ d, Rationalization.comp X X Y (iX d).asHom e.hom =
      Rationalization.comp X Y Y e.hom (iY d).asHom)
    (b : Gf) (hb : b ∈ K)
    (hη : ∀ z : Bf, ηY.1 z = Tate.rationalHomMap complexTest P e.hom (ηX.1 (z * (ρ b : Bf))))
    (x y : HarrisRegularPeriod D C)
    (hx : IsWeilFramePeriod D C u iX h fX ΩX ηX.1 x)
    (hy : IsWeilFramePeriod D C u iY h fY ΩY ηY.1 y) :
    classOf D C K x = classOf D C K y := by
  have hH (z : ℂ) : u.realRegularPeriodHom iY (u.regularFrameMap iX iY e he fX) z =
      u.realRegularPeriodHom iX fX z :=
    u.realRegularPeriodHom_map iX iY e he fX z
  obtain ⟨fM, hfM⟩ : ∃ fM, fM = u.regularFrameMap iX iY e he fX := ⟨_, rfl⟩
  rw [← hfM] at hH
  obtain ⟨g, hg⟩ := u.exists_eq_regularFrameMulRight iY fM fY
  have hUM : u.periodFrameUnit iY h fM ηY.1 = ρ b * u.periodFrameUnit iX h fX ηX.1 := by
    apply u.periodFrameUnit_eq_of_apply_one iY h fM
    rw [hη, one_mul, u.periodFrameUnit_spec iX h fX ηX.1 (ρ b : Bf), Units.val_mul, hfM,
      u.adelicRegularPeriodFrame_map iX iY h e he fX]
  have hUY : u.periodFrameUnit iY h fY ηY.1 =
      ρ b * u.periodFrameUnit iX h fX ηX.1 * (regularUnitDiagonal Af g)⁻¹ := by
    rw [hg, u.periodFrameUnit_mulRight iY h fM g, hUM]
  obtain ⟨cX, hcX⟩ := u.periodFrameUnit_normalizedForm preservation composition unitCoherence
    associativity comparison symmetry stability compatibility hX geometryX MX evaluationX iX h
    εX hεX lamX fX ΩX hBX ψ ηX
  obtain ⟨cY, hcY⟩ := u.periodFrameUnit_normalizedForm preservation composition unitCoherence
    associativity comparison symmetry stability compatibility hY geometryY MY evaluationY iY h
    εY hεY lamY fM ΩY hBY ψ ηY
  rw [hUM] at hcY
  obtain ⟨r, hr⟩ := exists_rat_of_frameForms D C (u.normalizedRegularForm iX fX ΩX)
    (u.normalizedRegularForm iY fM ΩY) (u.periodFrameUnit iX h fX ηX.1) b cX cY hcX
    (fun z z' => by simpa only [Units.val_mul] using hcY z z')
  have hpos : 0 < r := by
    have : IsSimpleRing A := D.simple
    have : Module.Free ℚ A := Module.Free.of_divisionRing ℚ A
    have : Module.Flat ℚ A := Module.Flat.of_free
    have hinj : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] ℝ ⊗[ℚ] A) :=
      Algebra.TensorProduct.includeRight_injective (algebraMap ℚ ℝ).injective
    have h1 : (1 : B) ≠ 0 := fun h10 => one_ne_zero (hinj (by rw [map_one, map_zero]; exact h10))
    refine rat_pos_of_positive (A := A) (u.normalizedRegularForm iX fX ΩX)
      (u.normalizedRegularForm iY fM ΩY) r hr (-u.realRegularPeriodHom iX fX Complex.I) 1 ?_ ?_
    · have := u.normalizedRegularForm_positive iX fX ΩX 1 h1
      rwa [conjugateHom_I] at this
    · have := u.normalizedRegularForm_positive iY fM ΩY 1 h1
      rwa [conjugateHom_I, hH] at this
  apply classOf_eq_of_formMultiple D C K x y g r hpos b hb
  · intro a a'
    rw [← hy.1, ← hx.1, hg, normalizedRegularForm_mulRight, hr]
  · rw [hy.2.1, hx.2.1, conjugateHom_I, conjugateHom_I, hg,
      u.realRegularPeriodHom_mulRight iY fM g, hH, mul_neg, neg_mul]
  · rw [hy.2.2, hx.2.2, hUY]

end Weil

end Langlands.Shimura.PEL
