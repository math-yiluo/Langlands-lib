import Langlands.Shimura.PEL.HarrisComplexPeriodClassInjective
import Langlands.Shimura.PEL.HarrisAlgebraizedPeriods
import Langlands.Shimura.PEL.HarrisFieldNumericalCondition
import Langlands.AbelianScheme.Tate.ComplexWeilFrameConstruction
import Langlands.Shimura.PEL.HarrisTaylorCMBaseAdmissibility
import Langlands.AlgebraicGeometry.Picard.RelativeDualSchemeExistenceProof
import Langlands.AlgebraicGeometry.Picard.RelativeDualSchemeGeometryProof
import Langlands.AlgebraicGeometry.FiniteEtale.IdentityPoint

/-! # Surjectivity of the period class map of numerical classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme Global
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme HarrisRegularPeriod HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.RegularHodge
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
  [Module.Finite ℚ A]
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : RationalProfiniteIntegerAdeleComparison)
  (u : ComplexExponentialSystem)
  (hpol : ComplexPolarizationRiemannStatement)
  (hreal : HarrisRealHodgeComparisonStatement D C)
  (hR : ComplexRiemannStatement)

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
set_option quotPrecheck false in
local notation "β" => Spec.map (CommRingCat.ofHom
  ((cmHarrisComplexEmbedding D C).comp (algebraMap F (AlgebraicClosure F))))
local notation "σ" => D.rationalInvolution
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] A)
set_option quotPrecheck false in
local notation "σf" => (σ).baseChange Af
local notation "ψ" => D.harrisHodgePELForm C
local notation "P" => (fun _ : ℕ => True)
local notation "PObj" => PositivePolarizedAction D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (S := ComplexBase)
local notation "Good" => PositiveObjectCondition D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C β)
local notation "Num" => HarrisNumericalWeilLevel.NumericalObjectCondition D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  L β

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- If `g s σ(g)` is the scalar `c`, then right multiplication by `g`
carries the twist by `s` of the scalar-extended reference form to `c` times
the reference form. -/
theorem harrisForm_mul_frame (R : Type) [CommRing R] [Algebra ℚ R]
    (g : (R ⊗[ℚ] A)ˣ) (s : Aˣ) (c : R)
    (hg : (g : R ⊗[ℚ] A) * (regularUnitDiagonal R s : R ⊗[ℚ] A) *
        ((σ).baseChange R) (g : R ⊗[ℚ] A) = algebraMap R (R ⊗[ℚ] A) c)
    (x y : R ⊗[ℚ] A) :
    D.harrisHodgePELFormBaseChange C R (x * (g : R ⊗[ℚ] A) * (regularUnitDiagonal R s))
        (y * (g : R ⊗[ℚ] A)) =
      c * D.harrisHodgePELFormBaseChange C R x y := by
  have h1 := D.harrisHodgePELFormBaseChange_right C R (((σ).baseChange R) (g : R ⊗[ℚ] A))
    (x * (g : R ⊗[ℚ] A) * (regularUnitDiagonal R s : R ⊗[ℚ] A)) y
  rw [AlgebraInvolution.apply_apply] at h1
  rw [← h1, show x * (g : R ⊗[ℚ] A) * (regularUnitDiagonal R s : R ⊗[ℚ] A) *
      ((σ).baseChange R) (g : R ⊗[ℚ] A) = x * ((g : R ⊗[ℚ] A) *
        (regularUnitDiagonal R s : R ⊗[ℚ] A) * ((σ).baseChange R) (g : R ⊗[ℚ] A)) by
      simp only [mul_assoc], hg, ← Algebra.commutes, ← Algebra.smul_def,
    LinearMap.map_smul₂, smul_eq_mul]

/-- A Harris–Taylor algebraization of the regular Hodge structure of a
regular period. -/
def periodAlgebraization (p : HarrisRegularPeriod D C) :
    HarrisHodgeAlgebraization D C u p.form p.hodge :=
  Classical.choice (exists_harrisHodgeAlgebraization D C u hR p.form p.hodge)

local notation "PA" => periodAlgebraization D C u hR

/-- The dual of the algebraized abelian scheme, with its evaluation data. -/
def periodDualData (p : HarrisRegularPeriod D C) :
    DualEvaluationData preservation stability (PA p).X :=
  dualEvaluationDataOfGeometry preservation stability (PA p).X
    (relativeDualSchemeExistence.{0} _ (PA p).X)
    (relativeDualSchemeGeometry.{0} _ (PA p).X _)

local notation "PW" => periodDualData D C preservation stability u hR

/-- The chosen correspondence between the polarizations of the algebraized
abelian scheme and the Riemann forms on its periods. -/
def periodPolarizationEquiv (p : HarrisRegularPeriod D C) :=
  (hpol.choose_spec.2 preservation composition unitCoherence associativity comparison
    symmetry stability square universality (PA p).X (u.obj (PA p).X) (PW p).hasDual
    (PW p).geometry (PW p).inversePoincare (PW p).evaluation).choose

local notation "PE" => periodPolarizationEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality u hpol hR

/-- The polarization of the algebraized abelian scheme whose Riemann form is
the algebraized form. -/
def periodPolarization (p : HarrisRegularPeriod D C) :=
  ((PE p).symm (PA p).form).1

local notation "PL" => periodPolarization D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality u hpol hR

omit [IsCMField F] in
/-- The finite Weil pairings of the algebraized polarization are the
exponentials of the algebraized integral form. -/
theorem periodPolarization_spec (p : HarrisRegularPeriod D C) (m : ℕ) (hm : 0 < m)
    (x y : (u.obj (PA p).X).periodLattice) :
    complexPolarizationWeilValue preservation composition unitCoherence associativity
        comparison symmetry stability (PA p).X (u.obj (PA p).X) (PW p).hasDual
        (PW p).geometry (PW p).inversePoincare (PW p).evaluation (PL p) m hm x y =
      TateTwist.Divisibility.complexExponentialRoot (polarizationSign hpol) m ^
        (PA p).form.integralForm x y := by
  have := (hpol.choose_spec.2 preservation composition unitCoherence associativity comparison
    symmetry stability square universality (PA p).X (u.obj (PA p).X) (PW p).hasDual
    (PW p).geometry (PW p).inversePoincare (PW p).evaluation).choose_spec
    ((PE p).symm (PA p).form) m hm x y
  have he : (hpol.choose_spec.2 preservation composition unitCoherence associativity
      comparison symmetry stability square universality (PA p).X (u.obj (PA p).X)
      (PW p).hasDual (PW p).geometry (PW p).inversePoincare (PW p).evaluation).choose
        ((PE p).symm (PA p).form) = (PA p).form :=
    (PE p).apply_symm_apply (PA p).form
  rw [he] at this
  exact this

omit [IsCMField F] in
/-- The algebraized rational action is faithful. -/
theorem periodAction_injective (p : HarrisRegularPeriod D C) :
    Function.Injective (PA p).action := by
  intro a b hab
  have ha := (PA p).action_eq a 1
  rw [hab, (PA p).action_eq b 1, mul_one, mul_one] at ha
  exact Algebra.TensorProduct.includeRight_injective (algebraMap ℚ ℝ).injective
    ((PA p).lieEquiv.injective ha).symm

omit [IsCMField F] in
/-- In the algebraized rational period frame, the normalized period form is
the twist of the reference form by the unit of the period. -/
theorem periodNormalizedForm_eq (p : HarrisRegularPeriod D C) :
    u.normalizedRegularForm (PA p).action (PA p).regularPeriodEquiv (PA p).form =
      regularFormTwist ψ p.form.unit := by
  ext a b
  apply (algebraMap ℚ ℝ).injective
  have := u.normalizedRegularForm_real (PA p).action (PA p).regularPeriodEquiv (PA p).form
    ((1 : ℝ) ⊗ₜ[ℚ] a) ((1 : ℝ) ⊗ₜ[ℚ] b)
  rw [(PA p).realRegularPeriodEquiv_eq, (PA p).form_eq, neg_neg] at this
  change _ = (ψ).baseChange ℝ (((1 : ℝ) ⊗ₜ[ℚ] a) * ((1 : ℝ) ⊗ₜ[ℚ] (p.form.unit : A)))
    ((1 : ℝ) ⊗ₜ[ℚ] b) at this
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.BilinForm.baseChange_tmul,
    LinearMap.BilinForm.baseChange_tmul, mul_one, ← Algebra.algebraMap_eq_smul_one,
    ← Algebra.algebraMap_eq_smul_one] at this
  exact this

/-- The original rational actions of `d` and of its positive involution are
adjoint for the algebraized rational Riemann form. -/
theorem periodRiemannForm_adjoint (p : HarrisRegularPeriod D C) (d : A)
    (v w : ℚ ⊗[ℤ] (u.obj (PA p).X).periodLattice) :
    (u.obj (PA p).X).rationalRiemannForm (PA p).form
        (u.rationalPeriodMap ((PA p).action d).asHom v) w =
      (u.obj (PA p).X).rationalRiemannForm (PA p).form v
        (u.rationalPeriodMap ((PA p).action ((D.harrisHodgePELAlgebra C).involution d)).asHom
          w) := by
  let := u.periodModule (PA p).action
  let G := (PA p).regularPeriodEquiv
  have hG (a b : A) : u.rationalPeriodMap ((PA p).action a).asHom (G b) = G (a * b) := by
    rw [← u.periodModule_smul (PA p).action a (G b), ← G.map_smul, smul_eq_mul]
  have hN (a b : A) : (u.obj (PA p).X).rationalRiemannForm (PA p).form (G a) (G b) =
      -ψ (a * (p.form.unit : A)) b := by
    have := congrArg (fun φ : LinearMap.BilinForm ℚ A => φ a b) (periodNormalizedForm_eq D C u hR p)
    change -((u.obj (PA p).X).rationalRiemannForm (PA p).form (G a) (G b)) =
      ψ (a * (p.form.unit : A)) b at this
    exact neg_eq_iff_eq_neg.mp this
  obtain ⟨a, rfl⟩ := G.surjective v
  obtain ⟨b, rfl⟩ := G.surjective w
  rw [hG, hG, hN, hN, mul_assoc, D.harrisHodgePELForm_left C d (a * (p.form.unit : A)) b]

include compatibility h in
/-- The algebraized action is compatible with the algebraized polarization and
the positive auxiliary involution: the involution is the adjoint for the
algebraized Riemann form, hence for the actual Weil pairing. -/
theorem periodObject_involutionCompatible (p : HarrisRegularPeriod D C) :
    letI := auxiliaryStarRing D C
    IsInvolutionCompatible preservation composition unitCoherence associativity comparison
      symmetry stability (PW p).hasDual (PW p).dualEndAdditivity (PW p).inversePoincare
      (PW p).evaluation (PW p).geometry (PA p).action.toRingHom
      (Rationalization.ofHom (PL p)) := by
  let := auxiliaryStarRing D C
  rw [isInvolutionCompatible_iff_complexWeil preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility (u.obj (PA p).X)
    (PW p).hasDual (PW p).geometry (PW p).inversePoincare (PW p).evaluation
    (PW p).dualEndAdditivity]
  intro d x y
  exact ComplexExponentialSystem.rationalWeilAdjoint_of_riemannForm preservation composition
    unitCoherence associativity comparison symmetry stability compatibility u (PW p).hasDual
    (PW p).geometry (PW p).inversePoincare (PW p).evaluation h (polarizationSign hpol)
    (polarizationSign_cases hpol) (PL p) (PA p).form
    (periodPolarization_spec D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality u hpol hR p)
    ((PA p).action d).asHom ((PA p).action (star d)).asHom
    (periodRiemannForm_adjoint D C u hR p d) x y

/-- The polarized complex action algebraizing a regular period. -/
def periodObject (p : HarrisRegularPeriod D C) : PObj :=
  letI := auxiliaryStarRing D C
  { actionObj := RationalAlgebraAction.of (PA p).X (PA p).action
    hasDual := (PW p).hasDual
    geometry := (PW p).geometry
    inversePoincare := (PW p).inversePoincare
    evaluation := (PW p).evaluation
    dualEndAdditivity := (PW p).dualEndAdditivity
    polarization := PL p
    isPolarization := ((PE p).symm (PA p).form).2
    faithful := periodAction_injective D C u hR p
    involutionCompatible := periodObject_involutionCompatible D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      compatibility h u hpol hR p }

local notation "PO" => periodObject D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h u hpol hR

/-- The algebraized object satisfies the Lie determinant condition. -/
theorem periodObject_good (p : HarrisRegularPeriod D C) : Good (PO p) :=
  (D.harrisRationalLieDeterminantCondition_complex_iff C u (PA p).X (PA p).action).mpr
    (PA p).lieCharpoly

/-- The algebraized object satisfies the numerical condition. -/
theorem periodObject_num (p : HarrisRegularPeriod D C) : Num (PO p) :=
  numericalCondition_of_lieDeterminant D C β (PA p).X (PA p).action
    (periodObject_good D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h u hpol hR p)

/-- The Riemann form of the polarization of the algebraized object is the
algebraized form. -/
theorem polarizationRiemannForm_periodObject (p : HarrisRegularPeriod D C) :
    polarizationRiemannForm D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality u hpol (PO p) = (PA p).form :=
  (PE p).apply_symm_apply (PA p).form

/-- Right multiplication by the frame of a regular period carries the
normalized period form of the algebraized frame to the multiplier of the
period times the reference form. -/
theorem periodFrame_form (p : HarrisRegularPeriod D C) (x y : Bf) :
    (u.normalizedRegularForm (PA p).action (PA p).regularPeriodEquiv (PA p).form).baseChange Af
        (x * (p.frame : Bf)) (y * (p.frame : Bf)) =
      (p.frame_similitude.choose : Af) * (ψ).baseChange Af x y := by
  rw [periodNormalizedForm_eq D C u hR p, regularFormTwist_baseChange]
  have hg : (p.frame : Bf) * (regularUnitDiagonal Af p.form.unit : Bf) * σf (p.frame : Bf) =
      algebraMap Af Bf (p.frame_similitude.choose : Af) := by
    have h0 := Units.ext_iff.mp p.frame_similitude.choose_spec
    simp only [Units.val_mul, AlgebraInvolution.units_val, AlgebraInvolution.scalarUnits,
      Units.coe_map] at h0
    exact h0
  exact harrisForm_mul_frame D C Af p.frame p.form.unit _ hg x y

/-- The Weil-compatible finite-adelic frame of the algebraized object given by
the frame of a regular period. -/
def periodWeilFrame (p : HarrisRegularPeriod D C) :
    ComplexWeilFrame D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h (PO p) :=
  letI := auxiliaryStarRing D C
  ComplexExponentialSystem.unitWeilFrame preservation composition unitCoherence associativity
    comparison symmetry stability compatibility u (PW p).hasDual (PW p).geometry
    (PW p).inversePoincare (PW p).evaluation (PA p).action h (polarizationSign hpol)
    (polarizationSign_cases hpol) (PL p) (PA p).regularPeriodEquiv (PA p).form
    (periodPolarization_spec D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality u hpol hR p)
    ψ p.frame p.frame_similitude.choose (periodFrame_form D C u hR p)

/-- A regular period is a regular period of the Weil frame of its
algebraization. -/
theorem isWeilFramePeriod_periodWeilFrame (p : HarrisRegularPeriod D C) :
    letI := auxiliaryStarRing D C
    IsWeilFramePeriod D C u (PO p).actionObj.action h (PA p).regularPeriodEquiv
      (polarizationRiemannForm D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality u hpol (PO p))
      (periodWeilFrame D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hR p).1 p := by
  let := auxiliaryStarRing D C
  rw [polarizationRiemannForm_periodObject]
  refine ⟨periodNormalizedForm_eq D C u hR p, ?_, ?_⟩
  · exact (by rw [(PA p).realRegularPeriodHom_eq, conjugateHom_conjugateHom] :
      p.hodge.hom = conjugateHom (u.realRegularPeriodHom (PA p).action (PA p).regularPeriodEquiv))
  · exact (u.periodFrameUnit_unitAdelicFrame (PA p).action h (PA p).regularPeriodEquiv
      p.frame).symm

/-- When the acting group is trivial, every right orbit is fixed. The actions
are implicit arguments, read off from the expected type. -/
theorem rightOrbit_mem_fixedPoints {G Γ X : Type*} {_ : Group G} {_ : Group Γ}
    {_ : MulAction Gᵐᵒᵖ X} {_ : MulAction Γ X} {_ : SMulCommClass Γ Gᵐᵒᵖ X}
    {U : Subgroup G} (hΓ : ∀ γ : Γ, γ = 1) (q : RightOrbit X U) :
    q ∈ MulAction.fixedPoints Γ (RightOrbit X U) := fun γ => by
  rw [hΓ γ]
  exact one_smul _ _

section Representatives

variable (hs : ∀ Y : Cover ComplexBase, Finite (Fiber (𝟙 ComplexBase) Y))
  (htor : TorsionFiniteEtaleStatement.{0})
  (hu : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(ComplexBase, ⊤)))
  [hμfin : ∀ k : Index (fun _ => True), IsFinite (mu ComplexBase k.val).X.hom]
  [hμet : ∀ k : Index (fun _ => True), Etale (mu ComplexBase k.val).X.hom]
  (additivity : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := ComplexBase))

local notation "Data" => HarrisLevelData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h
  (𝟙 ComplexBase) hs htor hu
local notation "numClassOf" => HarrisNumericalWeilLevel.classOf D C hΦ preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C β) compatibility h (𝟙 ComplexBase) hs htor hu additivity L β

/-- The algebraized object of a regular period with the level orbit of its
Weil frame; the orbit is fixed since the monodromy group at the identity
point is trivial. -/
def periodData (U : HarrisLevel D) (p : HarrisRegularPeriod D C) : Data U :=
  ⟨PO p, ⟨Quotient.mk _ (periodWeilFrame D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h u hpol hR
    p), rightOrbit_mem_fixedPoints (fundamentalGroup_identity_eq_one hs) _⟩⟩

include hR in
/-- Every period class at the inverse-opposite level is the period class of
a numerical class. -/
theorem numericalPeriodClass_surjective (U : HarrisLevel D) :
    Function.Surjective (numericalPeriodClass D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h u hpol
      hreal hs htor hu additivity (U := U)) := by
  intro c
  induction c using Quotient.inductionOn with
  | h p =>
  let x := periodData D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality compatibility h u hpol hR hs htor hu U p
  have hx : Good x.1 := periodObject_good D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h u hpol hR p
  have hn : Num x.1 := periodObject_num D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h u hpol hR p
  refine ⟨numClassOf x hx hn, ?_⟩
  exact (numericalPeriodClass_classOf D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h u hpol hreal hs htor hu
    additivity x hx hn).trans
    ((dataPeriodClass_eq D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h u hpol hreal hs htor hu x hx
      (periodWeilFrame D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hR p) rfl).trans
      (framePeriodClass_eq_classOf D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h u hpol hreal _ x.1 hx
        (periodWeilFrame D C preservation composition unitCoherence associativity comparison
          symmetry stability square universality compatibility h u hpol hR p)
        (PA p).regularPeriodEquiv p
        (isWeilFramePeriod_periodWeilFrame D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality compatibility h u
          hpol hR p)))

end Representatives

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
