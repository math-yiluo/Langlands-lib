import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbertDerivative
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRealRestriction

/-! # The real representation with a differentiated multiplier-one restriction -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField MeasureTheory
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Analysis Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.TraceFormula.IsotypicTrace
open scoped Classical TensorProduct Matrix.Norms.Operator

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "G₁" => normOne D.rationalInvolution
local notation "U" => normOneMultiplierOne D.rationalInvolution
local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "K" => D.archimedeanCentralizer C
local notation "Kc" => harrisUnitaryCompact n (E →+* ℝ) C.distinguished
local notation "e" => harrisNormOneMultiplierOneChart D C
local notation "σR" => (D.rationalInvolution).baseChange ℝ
local notation "p" => (σR).unitaryLieProjection D.injective_algebraMap_real
local notation "ℓmul" => (σR).lieMultiplier D.injective_algebraMap_real
local notation "𝔲₀" => ((σR).lieMultiplierHom D.injective_algebraMap_real).ker

/-- Exponentiation in a real multiplier-zero direction lands in the
multiplier-one subgroup of the real norm-one slice. -/
def multiplierOnePointsExp (X : 𝔲₀) : ↥((normOneMultiplierOne σ).toSubgroup) :=
  ⟨normOnePointsExp D C X, by
    change multiplier σ (D.pointsExp C X.val) = 1
    apply Units.ext
    change Real.exp (ℓmul X.val) = 1
    rw [show ℓmul X.val = 0 from X.prop, Real.exp_zero]⟩

omit [Module.Finite ℚ A] in
theorem multiplierOneChart_pointsExp (X : 𝔲₀) (t : ℝ) :
    e (multiplierOnePointsExp D C (t • X)) =
      harrisUnitaryExpCurve (harrisNormOneLieDirection D C X)
        (harrisNormOneLieDirection_mem_realForm D C X) t := by
  apply Subtype.ext
  apply Units.ext
  funext i
  change D.realMatrixEquiv C (D.realExp C ((t • X).val : ℝ ⊗[ℚ] A)) i =
    NormedSpace.exp (t • D.realMatrixEquiv C (X.val : ℝ ⊗[ℚ] A) i)
  rw [D.realMatrixEquiv_realExp C]
  have hExp : NormedSpace.exp (D.realMatrixEquiv C ((t • X).val : ℝ ⊗[ℚ] A)) i =
      NormedSpace.exp (D.realMatrixEquiv C ((t • X).val : ℝ ⊗[ℚ] A) i) :=
    NormedSpace.map_exp (Pi.evalRingHom (fun _ : I => Matrix (Fin n) (Fin n) ℂ) i)
      (continuous_apply i) (D.realMatrixEquiv C ((t • X).val : ℝ ⊗[ℚ] A))
  rw [hExp]
  change NormedSpace.exp (D.realMatrixEquiv C (t • (X.val : ℝ ⊗[ℚ] A)) i) = _
  rw [map_smul]
  rfl

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (β : normOne D.rationalInvolution →* (V →L[ℂ] V))
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)

local notation "γ" => multiplierOneMatrixAction D C β
local notation "γK" => (linearRepresentation (multiplierOneMatrixAction D C β)).comp
  (harrisUnitaryCompact n (E →+* ℝ) C.distinguished).subtype
local notation "βK" => harrisNormOneCompactAction D C β
local notation "extK" => harrisExtendedStabilizerAction D C χ β
local notation "Yfin" => (FiniteVectors.subrepresentation γK).toSubmodule
local notation "Vfin" => (FiniteVectors.subrepresentation extK).toSubmodule
local notation "hn" => Nat.zero_lt_of_lt D.rank_gt_one

omit [Module.Finite ℚ A] [CompleteSpace V] in
private theorem multiplierOneMatrixAction_compact : γK = βK := by
  apply MonoidHom.ext
  intro k
  apply LinearMap.ext
  intro v
  change β ((e).symm k.val : G₁) v = β (harrisNormOneCompactHom D C k) v
  exact congrArg (fun a : G₁ => β a v)
    (Subtype.ext (D.harrisNormOneGroupChart_symm_compact C k))

private def extendedMultiplierOneFiniteEquiv : Vfin ≃ₗ[ℂ] Yfin :=
  LinearEquiv.ofEq _ _ ((finitePart_extendNormOneAction D C χ β hn).trans
    (congrArg (fun k => (FiniteVectors.subrepresentation k).toSubmodule)
      (multiplierOneMatrixAction_compact D C β).symm))

local notation "j" => extendedMultiplierOneFiniteEquiv D C β χ

variable (s : ℂ)
  (π : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ
    (FiniteVectors.subrepresentation ((linearRepresentation (multiplierOneMatrixAction D C β)).comp
      (harrisUnitaryCompact n (E →+* ℝ) C.distinguished).subtype)).toSubmodule)

local notation "extLie" => extendNormOneLieAction D C s π

/-- Transport the positive-centre extension of the matrix Lie action to
the compact-finite space of the full real action. -/
def extendedMultiplierOneLie : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Vfin :=
  (j).symm.lieConj.toLieHom.comp extLie

omit [CompleteSpace V] in
set_option maxHeartbeats 850000 in
private theorem isGKModule_extendedMultiplierOneLie (hχ : Continuous χ)
    (hχ' : HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0)
    (hGK : (harrisUnitaryStabilizerPair n I d).IsGKModule
      (FiniteVectors.subrepresentation γK).toRepresentation π) :
    (D.archimedeanPair C).IsGKModule (FiniteVectors.subrepresentation extK).toRepresentation
      (extendedMultiplierOneLie D C β χ s π) := by
  let χpos := positiveScalarCharacter σ χ
  let γfin := (FiniteVectors.subrepresentation γK).toRepresentation
  have hg := harrisNormOneGKExtension D C hn χpos s γfin π
    (continuous_positiveScalarCharacter σ hχ) hχ' hGK
  refine isGKModule_of_linearEquiv (j).symm (fun k v => ?_) hg
  apply Subtype.ext
  change (χ (scalarCentral σ (harrisCompactScalar D C k).val) : ℂ) •
      γK (harrisCompactProjection D C hn k) (v : V) =
    extendNormOneAction σ χ β k.val (v : V)
  have hk := congrArg (fun R : Representation ℂ Kc V =>
    R (harrisCompactProjection D C hn k) (v : V)) (multiplierOneMatrixAction_compact D C β)
  exact (congrArg (fun w : V => (χ (scalarCentral σ (harrisCompactScalar D C k).val) : ℂ) • w)
    hk).trans (extendNormOneAction_stabilizer_apply D C χ β hn k (v : V)).symm

omit [Module.Finite ℚ A] [CompleteSpace V] in
set_option maxHeartbeats 850000 in
private theorem hasDerivAt_extendedMultiplierOneLie
    (hχ' : HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0)
    (hd : ∀ (c : ℝ → HarrisUnitaryGroup n I d) (Y : HarrisUnitaryLieAlgebra n I),
      IsHarrisUnitaryTangent c Y →
        ∀ x : Yfin, HasDerivAt (fun t => γ (c t) (x : V)) (π Y x : V) 0)
    (X : D.realLieAlgebra) (x : Vfin) :
    HasDerivAt (fun t : ℝ => extendNormOneAction σ χ β (D.pointsExp C (t • X)) (x : V))
      (extendedMultiplierOneLie D C β χ s π ((1 : ℂ) ⊗ₜ[ℝ] X) x : V) 0 := by
  let Y := harrisNormOneLieDirection D C (p X)
  let hY := harrisNormOneLieDirection_mem_realForm D C (p X)
  let c := harrisUnitaryExpCurve Y hY
  have hc : ∀ t : ℝ, γ (c t) = β (normOnePointsExp D C (t • p X)) := by
    intro t
    change β ((e).symm (c t) : G₁) = _
    exact congrArg (fun a : (U).toSubgroup => β a)
      ((congrArg (e).symm (multiplierOneChart_pointsExp D C (p X) t).symm).trans
        ((e).symm_apply_apply _))
  have hOrbit : HasDerivAt (fun t : ℝ => β (normOnePointsExp D C (t • p X)) (x : V))
      (π Y ((j) x) : V) 0 := by
    have hj : ((j) x : V) = (x : V) := LinearEquiv.coe_ofEq_apply _ x
    simpa only [hc, hj] using hd c Y (isHarrisUnitaryTangent_expCurve Y hY) ((j) x)
  have h := harrisNormOneExponentialDerivative D C χ β s X (x : V) (π Y ((j) x) : V) hχ' hOrbit
  let Z := (1 : ℂ) ⊗ₜ[ℝ] X
  have hFactor : (D.complexLieChartEquiv C Z).factor = (ℓmul X : ℂ) := by
    change (D.complexLieChartEquiv C ((1 : ℂ) ⊗ₜ[ℝ] X)).factor = _
    rw [D.complexLieChartEquiv_tmul C, one_smul]
    rfl
  change HasDerivAt (fun t : ℝ => extendNormOneAction σ χ β (D.pointsExp C (t • X)) (x : V))
    ((π (harrisUnitaryLieProjection n I (D.complexLieChartEquiv C Z)) ((j) x) : V) +
      ((D.complexLieChartEquiv C Z).factor / 2 * s) • (x : V)) 0
  rw [harrisUnitaryLieProjection_complexChart_tmul D C, hFactor]
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using h

/-- Extend an irreducible norm-one action with its differentiated matrix
restriction to the full real group by the specified positive-centre character. -/
def realRepresentationOfMultiplierOneDifferential
    (hχ : Continuous χ)
    (hχ' : HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0)
    (hc : IsContinuousRepresentation β) (hirr : IsTopologicallyIrreducible β)
    (h : HasMultiplierOneDifferential D C γ) : RealRepresentation.{0, 0, 0, 0} D C := by
  let ξ := h.choose
  have hx := h.choose_spec
  have hadm : IsAdmissibleGKModule βK :=
    (multiplierOneMatrixAction_compact D C β) ▸ hx.1
  exact
    { Space := V
      normedAddCommGroup := inferInstance
      innerProductSpace := inferInstance
      completeSpace := inferInstance
      action := extendNormOneAction σ χ β
      continuous_action := isContinuousRepresentation_extendNormOneAction σ hχ hc
      irreducible := (isTopologicallyIrreducible_extendNormOneAction_iff σ χ β).mpr hirr
      admissible := isAdmissible_extendNormOneAction D C χ β hadm
      lie := extendedMultiplierOneLie D C β χ s ξ
      isGKModule := isGKModule_extendedMultiplierOneLie D C β χ s ξ hχ hχ' hx.2.1
      differentiates := hasDerivAt_extendedMultiplierOneLie D C β χ s ξ hχ' hx.2.2 }

section AtLevel

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "Q" => LeftQuotient (rationalSubgroup D.rationalInvolution)

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))
  [T2Space (QuotientPoints D.rationalInvolution)]
  [LocallyCompactSpace (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]

local notation "X" => Lp ℂ 2 ν
local notation "α" => quotientRealAction D.rationalInvolution μH ν hν

set_option maxHeartbeats 1000000 in
/-- Extend an irreducible real constituent at finite level to the full real
group, using its matrix differential and the specified positive scalar character. -/
def fullRealRepresentationAtLevel (hJ : IsCompact (J : Set Gf))
    (W : Submodule ℂ X) [CompleteSpace W]
    (hWJ : W ≤ quotientLevelFixed σ μH ν hν J.toSubgroup) (hW₀ : W ≠ ⊥)
    (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ P : Submodule ℂ X, P ≤ W → IsClosed (P : Set X) →
      (∀ (a : G₁), ∀ x ∈ P, α a x ∈ P) → P = ⊥ ∨ P = W)
    (hχ : Continuous χ)
    (hχ' : HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0) :
    RealRepresentation.{0, 0, 0, 0} D C := by
  let r := restrictAction α W hW
  have hclosed : IsClosed (W : Set X) :=
    (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace W›).isClosed
  have hrIrr : IsTopologicallyIrreducible r := by
    refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hW₀, ?_⟩
    exact eq_bot_or_eq_top_of_isIrreducibleSubrepresentation (linearRepresentation α)
      ⟨hclosed, hW₀, hW, hWirr⟩ r (fun _ _ => rfl)
  let : T2Space Q := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  have hNorm (g : G₁) (x : W) : ‖r g x‖ = ‖x‖ :=
    norm_quotientRightRegular_apply Λ ν hν.right_invariant ((g, 1) : QuotientPoints σ) x
  have hInner (g : G₁) :=
    (LinearMap.norm_map_iff_inner_map_map (r g).toLinearMap).mp (hNorm g)
  have hrCont : IsContinuousRepresentation r := by
    refine Langlands.Analysis.TemperedComponent.isContinuousRepresentation_of_dense r
      (fun g => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun x => by rw [one_mul, hNorm])) Set.univ ?_ (fun x _ => ?_)
    · simp only [Submodule.span_univ, Submodule.top_coe, dense_univ]
    · apply continuous_induced_rng.mpr
      exact (continuous_quotientRightRegular_apply Λ ν hν.right_invariant (x : X)).comp
        (continuous_id.prodMk continuous_const)
  have hd := hasMultiplierOneDifferential_of_irreducible_normOne D C r μH ν hν J hJ
    hInner hrIrr W.subtypeₗᵢ (fun _ _ => rfl) (fun x => hWJ x.prop)
  exact realRepresentationOfMultiplierOneDifferential D C r χ s hχ hχ' hrCont hrIrr hd

set_option maxHeartbeats 1000000 in
/-- The extension has the prescribed full central character when the original
constituent has that character on the norm-one slice. -/
theorem exists_fullRealRepresentation_levelFixed (hJ : IsCompact (J : Set Gf))
    (W : Submodule ℂ X) [CompleteSpace W]
    (hWJ : W ≤ quotientLevelFixed σ μH ν hν J.toSubgroup) (hW₀ : W ≠ ⊥)
    (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ P : Submodule ℂ X, P ≤ W → IsClosed (P : Set X) →
      (∀ (a : G₁), ∀ x ∈ P, α a x ∈ P) → P = ⊥ ∨ P = W)
    (hχ : Continuous χ)
    (hχ' : HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0)
    (hω : ∀ (z : Subgroup.center G) (hz : z.val ∈ normOne σ),
      ∀ x ∈ W, α ⟨z.val, hz⟩ x = (χ z : ℂ) • x) :
    ∃ P : RealRepresentation.{0, 0, 0, 0} D C, HasCentralCharacter σ P.linearAction χ ∧
      ∃ u : W ≃ₗᵢ[ℂ] P.Space, ∀ (a : G₁) (x : W),
        u (restrictAction α W hW a x) = P.action a.val (u x) := by
  let r := restrictAction α W hW
  let P := fullRealRepresentationAtLevel D C χ s μH ν hν J hJ W hWJ hW₀ hW hWirr hχ hχ'
  refine ⟨P, (hasCentralCharacter_extendNormOneAction_iff σ χ r).mpr ?_,
    LinearIsometryEquiv.refl ℂ W, ?_⟩
  · intro z hz x
    exact Subtype.ext (hω z hz x x.prop)
  · intro a x
    change r a x = extendNormOneAction σ χ r a.val x
    exact (congrArg (fun T => T x) (extendNormOneAction_apply_normOne σ χ r a)).symm

end AtLevel

end Langlands.Shimura.KottwitzGlobal
