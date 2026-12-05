import Langlands.Shimura.PEL.HarrisWeilPeriodClasses
import Langlands.Shimura.PEL.HarrisComplexLieCoordinates
import Langlands.Shimura.PEL.HarrisNumericalWeilTower
import Langlands.AbelianScheme.ComplexPolarizationRiemannStatement
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientReduction

/-! # Period classes of polarized complex actions with Weil levels -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme Global
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme HarrisRegularPeriod HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.FiniteEtale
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

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
set_option quotPrecheck false in
local notation "β" => Spec.map (CommRingCat.ofHom
  ((cmHarrisComplexEmbedding D C).comp (algebraMap F (AlgebraicClosure F))))
local notation "σ" => D.rationalInvolution
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] A)
set_option quotPrecheck false in
local notation "σf" => (σ).baseChange Af
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
set_option quotPrecheck false in
local notation "ρ" => (σf).underlyingUnit
local notation "ψ" => D.harrisHodgePELForm C
local notation "P" => (fun _ : ℕ => True)
local notation "PObj" => PositivePolarizedAction D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (S := ComplexBase)
local notation "scalarEquiv" => D.harrisFiniteAdelicScalarExtensionContinuousEquiv
  (D.harrisHodgePELUnit C) (D.harrisHodgePELUnit_skew C)
local notation "Good" => PositiveObjectCondition D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C β)

/-- Weil-compatible finite-adelic frames, for the Harris trace form, of the
actual Tate module of a polarized complex action at the identity point. -/
abbrev ComplexWeilFrame (X : PObj) :=
  letI := auxiliaryStarRing D C
  Tate.WeilAdelicFrame preservation composition unitCoherence associativity comparison
    symmetry stability X.hasDual X.geometry X.inversePoincare X.evaluation compatibility
    X.polarization h X.actionObj.action A ψ (𝟙 ComplexBase)

/-- The sign of the exponential generator in the polarization comparison. -/
def polarizationSign : ℤ := hpol.choose

theorem polarizationSign_cases :
    polarizationSign hpol = 1 ∨ polarizationSign hpol = -1 :=
  hpol.choose_spec.1

/-- The Riemann form of the polarization of a polarized complex action. -/
def polarizationRiemannForm (X : PObj) :
    letI := auxiliaryStarRing D C
    ComplexRiemannForm (u.obj X.actionObj.abelianScheme).periodLattice :=
  letI := auxiliaryStarRing D C
  (hpol.choose_spec.2 preservation composition unitCoherence associativity comparison
    symmetry stability square universality X.actionObj.abelianScheme
    (u.obj X.actionObj.abelianScheme) X.hasDual X.geometry X.inversePoincare
    X.evaluation).choose ⟨X.polarization, X.isPolarization⟩

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- The finite Weil pairings of the polarization are the exponentials of the
integral Riemann form. -/
theorem polarizationRiemannForm_spec (X : PObj) (m : ℕ) (hm : 0 < m) :
    letI := auxiliaryStarRing D C
    ∀ x y : (u.obj X.actionObj.abelianScheme).periodLattice,
    complexPolarizationWeilValue preservation composition unitCoherence associativity
        comparison symmetry stability X.actionObj.abelianScheme
        (u.obj X.actionObj.abelianScheme) X.hasDual X.geometry X.inversePoincare
        X.evaluation X.polarization m hm x y =
      TateTwist.Divisibility.complexExponentialRoot (polarizationSign hpol) m ^
        (polarizationRiemannForm D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality u hpol X).integralForm x y :=
  letI := auxiliaryStarRing D C
  (hpol.choose_spec.2 preservation composition unitCoherence associativity comparison
    symmetry stability square universality X.actionObj.abelianScheme
    (u.obj X.actionObj.abelianScheme) X.hasDual X.geometry X.inversePoincare
    X.evaluation).choose_spec ⟨X.polarization, X.isPolarization⟩ m hm

/-- A rational regular frame of the period module, chosen using a Weil frame:
the Weil frame supplies the finite-adelic comparison from which such a frame
exists. -/
def weilRegularFrame (X : PObj)
    (η : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h X) :
    letI := auxiliaryStarRing D C
    u.RegularPeriodFrame X.actionObj.action :=
  letI := auxiliaryStarRing D C
  haveI : IsSimpleRing A := D.simple
  u.rationalRegularPeriodEquiv X.actionObj.action h η.1

omit [IsCMField F] in
include hreal in
/-- A Weil frame of a polarized complex action satisfying the Lie determinant
condition has a regular period. -/
theorem exists_framePeriod (X : PObj) (hX : Good X)
    (η : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h X) :
    letI := auxiliaryStarRing D C
    ∃ x : HarrisRegularPeriod D C,
      IsWeilFramePeriod D C u X.actionObj.action h
        (weilRegularFrame D C preservation composition unitCoherence associativity comparison
          symmetry stability square universality compatibility h u X η)
        (polarizationRiemannForm D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality u hpol X) η.1 x :=
  letI := auxiliaryStarRing D C
  exists_weilFramePeriod D C preservation composition unitCoherence associativity comparison
    symmetry stability compatibility u X.hasDual X.geometry X.inversePoincare X.evaluation
    X.actionObj.action h hreal (polarizationSign hpol) (polarizationSign_cases hpol)
    X.polarization _ _
    (polarizationRiemannForm_spec D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality u hpol X)
    ((D.harrisRationalLieDeterminantCondition_complex_iff C u X.actionObj.abelianScheme
      X.actionObj.action).mp hX) η

/-- The class at a level `K` of the regular period of a Weil frame. -/
def framePeriodClass (K : Subgroup Gf) (X : PObj) (hX : Good X)
    (η : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h X) : Classes D C K :=
  HarrisRegularPeriod.classOf D C K (exists_framePeriod D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h u hpol hreal X hX η).choose

omit [IsCMField F] in
/-- Weil frames of two polarized complex actions related by an equivariant
rational isomorphism have the same period class at `K`, when the second frame
is the transport of the first one after right multiplication by an element of
`K`. -/
theorem framePeriodClass_eq_of_iso (K : Subgroup Gf) (X Y : PObj) (hX : Good X) (hY : Good Y)
    (ηX : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h X)
    (ηY : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h Y)
    (e : letI := auxiliaryStarRing D C; X.actionObj ≅ Y.actionObj) (b : Gf) (hb : b ∈ K)
    (hη : letI := auxiliaryStarRing D C
      ∀ z : Bf, ηY.1 z = Tate.rationalHomMap complexTest P
      (RationalAlgebraAction.underlyingIso e).hom (ηX.1 (z * (ρ b : Bf)))) :
    framePeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal K Y hY ηY =
      framePeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal K X hX ηX :=
  letI := auxiliaryStarRing D C
  (classOf_eq_of_weilFrames D C preservation composition unitCoherence associativity
    comparison symmetry stability compatibility u X.hasDual X.geometry X.inversePoincare
    X.evaluation Y.hasDual Y.geometry Y.inversePoincare Y.evaluation X.actionObj.action
    Y.actionObj.action h K (polarizationSign hpol) (polarizationSign_cases hpol)
    X.polarization _ _
    (polarizationRiemannForm_spec D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality u hpol X) ηX
    (polarizationSign hpol) (polarizationSign_cases hpol) Y.polarization _ _
    (polarizationRiemannForm_spec D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality u hpol Y) ηY
    (RationalAlgebraAction.underlyingIso e) (RationalAlgebraAction.intertwines e.hom) b hb hη
    _ _
    (exists_framePeriod D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u hpol hreal X hX
      ηX).choose_spec
    (exists_framePeriod D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u hpol hreal Y hY
      ηY).choose_spec).symm

omit [IsCMField F] in
/-- The period class of a Weil frame is the class of any regular period of
the frame, whatever rational regular frame is used. -/
theorem framePeriodClass_eq_classOf (K : Subgroup Gf) (X : PObj) (hX : Good X)
    (η : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h X)
    (f : letI := auxiliaryStarRing D C; u.RegularPeriodFrame X.actionObj.action)
    (x : HarrisRegularPeriod D C)
    (hx : letI := auxiliaryStarRing D C
      IsWeilFramePeriod D C u X.actionObj.action h f
        (polarizationRiemannForm D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality u hpol X) η.1 x) :
    framePeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal K X hX η =
      HarrisRegularPeriod.classOf D C K x := by
  let := auxiliaryStarRing D C
  exact classOf_eq_of_weilFrames D C preservation composition unitCoherence associativity
    comparison symmetry stability compatibility u X.hasDual X.geometry X.inversePoincare
    X.evaluation X.hasDual X.geometry X.inversePoincare X.evaluation X.actionObj.action
    X.actionObj.action h K (polarizationSign hpol) (polarizationSign_cases hpol)
    X.polarization _ _
    (polarizationRiemannForm_spec D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality u hpol X) η
    (polarizationSign hpol) (polarizationSign_cases hpol) X.polarization _ _
    (polarizationRiemannForm_spec D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality u hpol X) η
    (RationalAlgebraAction.underlyingIso (Iso.refl X.actionObj))
    (RationalAlgebraAction.intertwines (Iso.refl X.actionObj).hom) 1 K.one_mem
    (fun z => by
      rw [map_one, Units.val_one, mul_one]
      exact (LinearMap.congr_fun (Tate.rationalHomMap_identity complexTest P) (η.1 z)).symm)
    _ _
    (exists_framePeriod D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u hpol hreal X hX
      η).choose_spec hx

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- Precomposing a Weil frame with right multiplication by `b` replaces a
regular period of the frame by its translate by `b`. -/
theorem isWeilFramePeriod_translate (X : PObj)
    (f : letI := auxiliaryStarRing D C; u.RegularPeriodFrame X.actionObj.action)
    (Ω : letI := auxiliaryStarRing D C
      ComplexRiemannForm (u.obj X.actionObj.abelianScheme).periodLattice)
    (η η' : ComplexWeilFrame D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h X) (b : Gf)
    (hη : letI := auxiliaryStarRing D C
      ∀ z : Bf, η'.1 z = η.1 (z * (ρ b : Bf)))
    (x : HarrisRegularPeriod D C)
    (hx : letI := auxiliaryStarRing D C
      IsWeilFramePeriod D C u X.actionObj.action h f Ω η.1 x) :
    letI := auxiliaryStarRing D C
    IsWeilFramePeriod D C u X.actionObj.action h f Ω η'.1 (translateFrame D C b x) := by
  let := auxiliaryStarRing D C
  refine ⟨hx.1, hx.2.1, ?_⟩
  change ρ b * x.frame = _
  rw [hx.2.2]
  exact (u.periodFrameUnit_of_mul_right X.actionObj.action h f η.1 η'.1 (ρ b) hη).symm

omit [IsCMField F] in
/-- Weil frames of two polarized complex actions related by an equivariant
rational isomorphism and right multiplication by an element of the
transported level of `U` have the same period class at the inverse-opposite
level of `U`. -/
theorem framePeriodClass_eq_of_scalarRight (U : HarrisLevel D) (X Y : PObj) (hX : Good X)
    (hY : Good Y)
    (ηX : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h X)
    (ηY : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h Y)
    (e : letI := auxiliaryStarRing D C; X.actionObj ≅ Y.actionObj)
    (k : ScalarExtensionSimilitudes A A Af ψ)
    (hk : k ∈ ((hodgeLevelFunctor D C).obj U).toSubgroup)
    (hη : letI := auxiliaryStarRing D C
      ∀ z : Bf, ηY.1 z = Tate.rationalHomMap complexTest P
        (RationalAlgebraAction.underlyingIso e).hom (ηX.1 (k.1.1 z))) :
    framePeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal
        (CompactOpenLevel.inverseOpposite U).subgroup Y hY ηY =
      framePeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal
        (CompactOpenLevel.inverseOpposite U).subgroup X hX ηX := by
  let := auxiliaryStarRing D C
  obtain ⟨g, rfl⟩ : ∃ g, scalarEquiv g = k := ⟨(scalarEquiv).symm k, (scalarEquiv).apply_symm_apply k⟩
  have hg : g ∈ U.subgroup := (hodgeLevelFunctor_obj_mem D C U g).mp hk
  refine framePeriodClass_eq_of_iso D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h u hpol hreal
    _ X Y hX hY ηX ηY e g.unop ?_ hη
  rw [CompactOpenLevel.mem_inverseOpposite, MulOpposite.op_inv, MulOpposite.op_unop]
  exact U.subgroup.inv_mem hg

section Representatives

variable (hs : ∀ Y : Cover ComplexBase, Finite (Fiber (𝟙 ComplexBase) Y))
  (htor : TorsionFiniteEtaleStatement.{0})
  (hu : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(ComplexBase, ⊤)))
  [hμfin : ∀ k : Index (fun _ => True), IsFinite (mu ComplexBase k.val).X.hom]
  [hμet : ∀ k : Index (fun _ => True), Etale (mu ComplexBase k.val).X.hom]

local notation "Data" => HarrisLevelData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h
  (𝟙 ComplexBase) hs htor hu

/-- The period class, at the inverse-opposite level, of a representative
polarized complex action with a level orbit of Weil frames: the class of the
regular period of any frame of the orbit. -/
def dataPeriodClass {U : HarrisLevel D} (x : Data U) (hx : Good x.1) :
    Classes D C (CompactOpenLevel.inverseOpposite U).subgroup := by
  letI := auxiliaryStarRing D C
  letI := Tate.weilAdelicFrameRightAction preservation composition unitCoherence associativity
    comparison symmetry stability x.1.hasDual x.1.geometry x.1.inversePoincare x.1.evaluation
    compatibility x.1.polarization h x.1.actionObj.action A ψ (𝟙 ComplexBase)
  exact Quotient.lift (s := rightOrbitSetoid ((hodgeLevelFunctor D C).obj U).toSubgroup)
    (framePeriodClass D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h u hpol hreal
      (CompactOpenLevel.inverseOpposite U).subgroup x.1 hx)
    (fun η η' ⟨k, hk, hηη'⟩ => (framePeriodClass_eq_of_scalarRight D C preservation
      composition unitCoherence associativity comparison symmetry stability square
      universality compatibility h u hpol hreal U x.1 x.1 hx hx η η' (Iso.refl _) k hk
      (fun z => by
        subst hηη'
        exact (LinearMap.congr_fun (Tate.rationalHomMap_identity complexTest P)
          (η.1 (k.1.1 z))).symm)).symm)
    x.2.1

omit [IsCMField F] in
/-- The period class of a representative is the period class of any Weil
frame of its level orbit. -/
theorem dataPeriodClass_eq {U : HarrisLevel D} (x : Data U) (hx : Good x.1)
    (η : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h x.1)
    (hη : x.2.1 = Quotient.mk _ η) :
    dataPeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal hs htor hu x hx =
      framePeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal
        (CompactOpenLevel.inverseOpposite U).subgroup x.1 hx η := by
  let := auxiliaryStarRing D C
  change Quotient.lift _ _ x.2.1 = _
  rw [hη]
  rfl

variable (additivity : PositivePairAdditivity D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (S := ComplexBase))

omit [IsCMField F] in
/-- Representatives related by a polarized rational isogeny that transports
the level orbit of the first to the level orbit of the second have the same
period class. -/
theorem dataPeriodClass_eq_of_levelIso {U : HarrisLevel D} (x y : Data U) (hx : Good x.1)
    (hy : Good y.1) (q : ℚˣ)
    (e : letI := auxiliaryStarRing D C; x.1.actionObj ≅ y.1.actionObj)
    (he : letI := auxiliaryStarRing D C
      PolarizedWeilLevel.Multiple preservation composition unitCoherence associativity
        comparison symmetry stability square universality additivity x.1 y.1 q e)
    (hxy : letI := auxiliaryStarRing D C
      PolarizedWeilLevel.levelIso preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h A ψ
        (𝟙 ComplexBase) hs htor hu additivity x.1 y.1 ((hodgeLevelFunctor D C).obj U) q e he
        x.2 = y.2) :
    dataPeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal hs htor hu x hx =
      dataPeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal hs htor hu y hy := by
  let := auxiliaryStarRing D C
  obtain ⟨X, o, ho⟩ := x
  obtain ⟨Y, o', ho'⟩ := y
  induction o using Quotient.inductionOn with
  | h η =>
  induction o' using Quotient.inductionOn with
  | h η' =>
  obtain ⟨k, hk, hk'⟩ := Quotient.exact (congrArg Subtype.val hxy)
  exact (dataPeriodClass_eq D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h u hpol hreal hs htor hu
      ⟨X, ⟨Quotient.mk _ η, ho⟩⟩ hx η rfl).trans
    ((framePeriodClass_eq_of_scalarRight D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h u hpol
      hreal U X Y hx hy η η' e k hk
      (fun z => (congrArg (fun θ => θ.1 z) hk').trans rfl)).symm.trans
      (dataPeriodClass_eq D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal hs htor hu
        ⟨Y, ⟨Quotient.mk _ η', ho'⟩⟩ hy η' rfl).symm)

omit [IsCMField F] in
/-- The period class of a transported representative is the transport of the
period class, along an arrow of inverse-opposite levels whose element is the
inverse of the original element. -/
theorem dataPeriodClass_map {U V : HarrisLevel D} (f : U ⟶ V) (x : Data U) (hx : Good x.1)
    (f' : CompactOpenLevel.inverseOpposite U ⟶ CompactOpenLevel.inverseOpposite V)
    (hf' : f'.element = (MulOpposite.unop f.element)⁻¹) :
    dataPeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal hs htor hu
        (HarrisNumericalWeilLevel.mapRepresentative D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality compatibility h
          (𝟙 ComplexBase) hs htor hu f x) hx =
      HarrisRegularPeriod.translate D C f'
        (dataPeriodClass D C preservation composition unitCoherence associativity comparison
          symmetry stability square universality compatibility h u hpol hreal hs htor hu
          x hx) := by
  let := auxiliaryStarRing D C
  obtain ⟨X, o, ho⟩ := x
  induction o using Quotient.inductionOn with
  | h η =>
  let := Tate.weilAdelicFrameRightAction preservation composition unitCoherence associativity
    comparison symmetry stability X.hasDual X.geometry X.inversePoincare X.evaluation
    compatibility X.polarization h X.actionObj.action A ψ (𝟙 ComplexBase)
  obtain ⟨p, hp⟩ := exists_framePeriod D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h u hpol hreal X hx η
  have hR := (dataPeriodClass_eq D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h u hpol hreal hs htor hu
    ⟨X, ⟨Quotient.mk _ η, ho⟩⟩ hx η rfl).trans
    (framePeriodClass_eq_classOf D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u hpol hreal _ X hx η
      _ p hp)
  obtain ⟨η₁, hη₁, hη₁'⟩ : ∃ η₁ : ComplexWeilFrame D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h X,
      (HarrisNumericalWeilLevel.mapRepresentative D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality compatibility h
        (𝟙 ComplexBase) hs htor hu f ⟨X, ⟨Quotient.mk _ η, ho⟩⟩).2.1 = Quotient.mk _ η₁ ∧
      ∀ z : Bf, η₁.1 z = η.1 (z * (ρ (MulOpposite.unop f.element) : Bf)) :=
    ⟨_, rfl, fun _ => rfl⟩
  refine (dataPeriodClass_eq D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h u hpol hreal hs htor hu
    (HarrisNumericalWeilLevel.mapRepresentative D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h
      (𝟙 ComplexBase) hs htor hu f ⟨X, ⟨Quotient.mk _ η, ho⟩⟩) hx η₁ hη₁).trans ?_
  rw [hR]
  change _ = HarrisRegularPeriod.classOf D C _ (translateFrame D C f'.element⁻¹ p)
  rw [hf', inv_inv]
  exact framePeriodClass_eq_classOf D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h u hpol hreal _ X hx η₁
    _ _ (isWeilFramePeriod_translate D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u X _ _ η η₁
      (MulOpposite.unop f.element) hη₁' p hp)

local notation "Num" => HarrisNumericalWeilLevel.NumericalObjectCondition D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  L β
local notation "NumClasses" => HarrisNumericalWeilLevel.IsoClass D C hΦ preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C β) compatibility h (𝟙 ComplexBase) hs htor hu additivity L β
local notation "numClassOf" => HarrisNumericalWeilLevel.classOf D C hΦ preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C β) compatibility h (𝟙 ComplexBase) hs htor hu additivity L β
local notation "numSurjective" => HarrisNumericalWeilLevel.classOf_surjective D C hΦ preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C β) compatibility h (𝟙 ComplexBase) hs htor hu additivity L β

/-- The period class, at the inverse-opposite level, of a class of numerical
representatives: the period class of a chosen representative. -/
def numericalPeriodClass {U : HarrisLevel D} (c : NumClasses U) :
    Classes D C (CompactOpenLevel.inverseOpposite U).subgroup :=
  dataPeriodClass D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality compatibility h u hpol hreal hs htor hu
    (numSurjective c).choose (numSurjective c).choose_spec.choose

/-- The period class of the class of a representative is the period class of
the representative. -/
theorem numericalPeriodClass_classOf {U : HarrisLevel D} (x : Data U) (hx : Good x.1)
    (hn : Num x.1) :
    numericalPeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal hs htor hu
        additivity (numClassOf x hx hn) =
      dataPeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal hs htor hu x hx := by
  obtain ⟨hy, hny, hc⟩ := (numSurjective (numClassOf x hx hn)).choose_spec
  obtain ⟨q, e, he, hxy⟩ := (HarrisNumericalWeilLevel.classOf_eq_iff D C hΦ preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    (D.harrisTaylorReflexStructure C β) compatibility h (𝟙 ComplexBase) hs htor hu additivity
    L β _ x hy hx hny hn).mp hc
  exact dataPeriodClass_eq_of_levelIso D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h u hpol hreal hs htor hu
    additivity _ x hy hx q e he hxy

/-- The period class map commutes with the transporter maps. -/
theorem numericalPeriodClass_map {U V : HarrisLevel D} (f : U ⟶ V) (c : NumClasses U)
    (f' : CompactOpenLevel.inverseOpposite U ⟶ CompactOpenLevel.inverseOpposite V)
    (hf' : f'.element = (MulOpposite.unop f.element)⁻¹) :
    numericalPeriodClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal hs htor hu
        additivity (HarrisNumericalWeilLevel.classMap D C hΦ preservation composition
          unitCoherence associativity comparison symmetry stability square universality
          (D.harrisTaylorReflexStructure C β) compatibility h (𝟙 ComplexBase) hs htor hu
          additivity L β f c) =
      HarrisRegularPeriod.translate D C f'
        (numericalPeriodClass D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality compatibility h u hpol hreal hs
          htor hu additivity c) := by
  obtain ⟨x, hx, hn, rfl⟩ := numSurjective c
  rw [HarrisNumericalWeilLevel.classMap_classOf,
    numericalPeriodClass_classOf D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u hpol hreal hs htor hu
      additivity,
    numericalPeriodClass_classOf D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u hpol hreal hs htor hu
      additivity]
  exact dataPeriodClass_map D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality compatibility h u hpol hreal hs htor hu f x hx f' hf'

end Representatives

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
