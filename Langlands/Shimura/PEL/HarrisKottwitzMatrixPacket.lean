import Langlands.Shimura.PEL.HarrisKottwitzNormOneMatrixTests
import Langlands.Shimura.PEL.HarrisKottwitzNormOnePacket

/-! # The Harris packet in the signature unitary group -/

noncomputable section

open NumberField Algebra MeasureTheory Langlands.Archimedean
open scoped Classical InnerProductSpace Matrix.Norms.Operator

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

section MatrixRepresentation

variable (n : ℕ) (I : Type u) [DecidableEq I] (d : I)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "Kc" => harrisUnitaryCompact n I d
local notation "L₁" => HarrisUnitaryLieAlgebra n I
local notation "P₁" => harrisUnitaryStabilizerPair n I d

/-- The compact action of a bounded representation of the signature unitary group. -/
def harrisMatrixCompactAction {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (π : U →* (V →L[ℂ] V)) : Representation ℂ Kc V :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (π.comp (Kc).subtype)

/-- A Hilbert realization in matrix coordinates, with its differentiated action
on the finite vectors for the matrix compact subgroup. -/
structure HarrisMatrixRealRepresentation where
  /-- The Hilbert space of the matrix action. -/
  Space : Type h
  /-- The normed additive group of the Hilbert space. -/
  [normedAddCommGroup : NormedAddCommGroup Space]
  /-- The complex inner product giving the norm. -/
  [innerProductSpace : InnerProductSpace ℂ Space]
  /-- Completeness in the induced norm. -/
  [completeSpace : CompleteSpace Space]
  action : U →* (Space →L[ℂ] Space)
  continuous_action : IsContinuousRepresentation action
  irreducible : IsTopologicallyIrreducible action
  admissible : IsAdmissibleGKModule (harrisMatrixCompactAction n I d action)
  lie : L₁ →ₗ⁅ℂ⁆ Module.End ℂ
    (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d action)).toSubmodule
  isGKModule : (P₁).IsGKModule
    (FiniteVectors.representation (harrisMatrixCompactAction n I d action)) lie
  differentiates (Y : L₁) (hY : Y ∈ harrisUnitaryRealForm n I d)
      (x : (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d action)).toSubmodule) :
    HasDerivAt (fun t : ℝ => action (harrisUnitaryExpCurve Y hY t) (x : Space))
      (lie Y x : Space) 0

attribute [instance] HarrisMatrixRealRepresentation.normedAddCommGroup
  HarrisMatrixRealRepresentation.innerProductSpace HarrisMatrixRealRepresentation.completeSpace

/-- Unitarity and square-integrability of the matrix coefficients of compact-finite vectors. -/
def IsHarrisMatrixDiscreteSeries {V : Type h} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : U →* (V →L[ℂ] V)) (μ : Measure U) : Prop :=
  (∀ (g : U) (x y : V), ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
    ∀ x y : (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d π)).toSubmodule,
      MemLp (fun g : U => ⟪(x : V), π g (y : V)⟫_ℂ) 2 μ

variable {n I d}

/-- Bounded equivalence of Hilbert realizations of the signature unitary group. -/
def HarrisMatrixRealRepresentation.IsEquivalent
    (R S : HarrisMatrixRealRepresentation.{u,h} n I d) : Prop :=
  ∃ e : R.Space ≃L[ℂ] S.Space, ∀ g x, e (R.action g x) = S.action g (e x)

theorem HarrisMatrixRealRepresentation.isEquivalent_equivalence :
    Equivalence (IsEquivalent.{u,h} (n := n) (I := I) (d := d)) := by
  refine ⟨fun R => ⟨ContinuousLinearEquiv.refl ℂ R.Space, fun _ _ => rfl⟩, ?_, ?_⟩
  · rintro R S ⟨e, he⟩
    refine ⟨e.symm, fun g x => e.injective ?_⟩
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  · rintro R S T ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e.trans f, fun g x => ?_⟩
    change f (e (R.action g x)) = T.action g (f (e x))
    rw [he, hf]

variable (n I d)
  {V₀ : Type a} [AddCommGroup V₀] [Module ℂ V₀]

/-- Packet membership in matrix coordinates for a measure, a central character
and a specified infinitesimal character. -/
def IsHarrisMatrixPacketMember (μ : Measure U) (η : Subgroup.center U →* ℂˣ)
    (ξ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ V₀) (R : HarrisMatrixRealRepresentation.{u,h} n I d) : Prop :=
  IsHarrisMatrixDiscreteSeries n I d R.action μ ∧
    (∀ (z : Subgroup.center U) (x : R.Space), R.action z.val x = (η z : ℂ) • x) ∧
    HasCommonInfinitesimalCharacter ξ R.lie

private def matrixPacketSetoid (μ : Measure U) (η : Subgroup.center U →* ℂˣ)
    (ξ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ V₀) :
    Setoid {R : HarrisMatrixRealRepresentation.{u,h} n I d //
      IsHarrisMatrixPacketMember n I d μ η ξ R} :=
  Setoid.comap Subtype.val
    ⟨HarrisMatrixRealRepresentation.IsEquivalent, HarrisMatrixRealRepresentation.isEquivalent_equivalence⟩

/-- Bounded equivalence classes of packet members in matrix coordinates. -/
abbrev HarrisMatrixPacketClasses (μ : Measure U) (η : Subgroup.center U →* ℂˣ)
    (ξ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ V₀) :=
  Quotient (matrixPacketSetoid.{u,a,h} n I d μ η ξ)

end MatrixRepresentation

section Transport

private theorem isContinuousRepresentation_precomp
    {G H V : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : G ≃ₜ* H) {π : H →* (V →L[ℂ] V)} (hπ : IsContinuousRepresentation π) :
    IsContinuousRepresentation (π.comp e.toMonoidHom) :=
  hπ.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)

private theorem isTopologicallyIrreducible_precomp
    {G H V : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : G ≃ₜ* H) {π : H →* (V →L[ℂ] V)} (hπ : IsTopologicallyIrreducible π) :
    IsTopologicallyIrreducible (π.comp e.toMonoidHom) := by
  refine ⟨hπ.1, fun W hW hstable => hπ.2 W hW ?_⟩
  intro g x hx
  obtain ⟨g', rfl⟩ := e.surjective g
  exact hstable g' x hx

variable {K L V : Type*} [Group K] [TopologicalSpace K] [LieRing L] [LieAlgebra ℂ L]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {ρ τ : Representation ℂ K V}

private def finiteLieOfEq (hρ : ρ = τ)
    (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ (FiniteVectors.subrepresentation ρ).toSubmodule) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (FiniteVectors.subrepresentation τ).toSubmodule :=
  hρ ▸ ξ

private theorem finiteLieOfEq_isGKModule (hρ : ρ = τ) (P : HarishChandraPair K L)
    {ξ : L →ₗ⁅ℂ⁆ Module.End ℂ (FiniteVectors.subrepresentation ρ).toSubmodule}
    (hξ : P.IsGKModule (FiniteVectors.representation ρ) ξ) :
    P.IsGKModule (FiniteVectors.representation τ) (finiteLieOfEq hρ ξ) := by
  cases hρ
  exact hξ

omit [TopologicalSpace K] in
private theorem finiteLieOfEq_hasDerivAt (hρ : ρ = τ)
    (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ (FiniteVectors.subrepresentation ρ).toSubmodule)
    (Y : L) (f : ℝ → V → V)
    (hf : ∀ x : (FiniteVectors.subrepresentation ρ).toSubmodule,
      HasDerivAt (fun t => f t x.val) (ξ Y x : V) 0)
    (x : (FiniteVectors.subrepresentation τ).toSubmodule) :
    HasDerivAt (fun t => f t x.val) (finiteLieOfEq hρ ξ Y x : V) 0 := by
  cases hρ
  exact hf x

omit [TopologicalSpace K] in
private theorem finiteLieOfEq_hasCommonInfinitesimalCharacter_iff (hρ : ρ = τ)
    {V₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀] (ζ : L →ₗ⁅ℂ⁆ Module.End ℂ V₀)
    (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ (FiniteVectors.subrepresentation ρ).toSubmodule) :
    HasCommonInfinitesimalCharacter ζ (finiteLieOfEq hρ ξ) ↔
      HasCommonInfinitesimalCharacter ζ ξ := by
  cases hρ
  rfl

end Transport

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "chart" => harrisNormOneMatrixChart D C
local notation "groupChart" => harrisNormOneGroupChart D C

private theorem matrixCompactAction_comp_chartSymm
    (hr : 3 ≤ n ∨ ∃ i, i ≠ d) {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (π : G₁ →* (V →L[ℂ] V)) :
    harrisMatrixCompactAction n I d (π.comp (chart hr).symm.toMonoidHom) =
      harrisNormOneCompactAction D C π := by
  apply MonoidHom.ext
  intro k
  apply LinearMap.ext
  intro x
  change π ((chart hr).symm k.val) x = π (harrisNormOneCompactHom D C k) x
  rw [← harrisNormOneMatrixChart_compact D C hr k, ContinuousMulEquiv.symm_apply_apply]

private theorem normOneCompactAction_comp_chart
    (hr : 3 ≤ n ∨ ∃ i, i ≠ d) {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (π : U →* (V →L[ℂ] V)) :
    harrisNormOneCompactAction D C (π.comp (chart hr).toMonoidHom) =
      harrisMatrixCompactAction n I d π := by
  apply MonoidHom.ext
  intro k
  apply LinearMap.ext
  intro x
  change π ((chart hr) (harrisNormOneCompactHom D C k)) x = π k.val x
  rw [harrisNormOneMatrixChart_compact]

variable {D C}

/-- Carry an actual norm-one action to the signature unitary group. -/
def NormOneRealRepresentation.toMatrix (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    (R : NormOneRealRepresentation.{u,v,w,h} D C hr) :
    HarrisMatrixRealRepresentation.{u,h} n I d := by
  let e := (chart hr).symm
  have hK := (matrixCompactAction_comp_chartSymm D C hr R.action).symm
  exact {
    Space := R.Space
    action := R.action.comp e.toMonoidHom
    continuous_action := isContinuousRepresentation_precomp e R.continuous_action
    irreducible := isTopologicallyIrreducible_precomp e R.irreducible
    admissible := hK ▸ R.admissible
    lie := finiteLieOfEq hK R.lie
    isGKModule := finiteLieOfEq_isGKModule hK _ R.isGKModule
    differentiates := fun Y hY x =>
      finiteLieOfEq_hasDerivAt hK R.lie Y _ (R.differentiates Y hY) x }

/-- Realize a matrix Hilbert action on the actual norm-one slice. -/
def HarrisMatrixRealRepresentation.toNormOne (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    (S : HarrisMatrixRealRepresentation.{u,h} n I d) :
    NormOneRealRepresentation.{u,v,w,h} D C hr := by
  let e := chart hr
  have hK := (normOneCompactAction_comp_chart D C hr S.action).symm
  refine {
    Space := S.Space
    action := S.action.comp e.toMonoidHom
    continuous_action := isContinuousRepresentation_precomp e S.continuous_action
    irreducible := isTopologicallyIrreducible_precomp e S.irreducible
    admissible := hK ▸ S.admissible
    lie := finiteLieOfEq hK S.lie
    isGKModule := finiteLieOfEq_isGKModule hK _ S.isGKModule
    differentiates := ?_ }
  intro Y hY x
  change HasDerivAt
    (fun t : ℝ => S.action (e ((groupChart hr).symm (harrisUnitaryExpCurve Y hY t))) x.val)
    (finiteLieOfEq hK S.lie Y x : S.Space) 0
  have he (g : U) : e ((groupChart hr).symm g) = g := e.apply_symm_apply g
  simp_rw [he]
  exact finiteLieOfEq_hasDerivAt hK S.lie Y _ (S.differentiates Y hY) x

variable (D C)

private theorem matrixDiscreteSeries_comp_chartSymm_iff
    (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (μ : Measure G₁)
    {V : Type h} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G₁ →* (V →L[ℂ] V)) :
    IsHarrisMatrixDiscreteSeries n I d (π.comp (chart hr).symm.toMonoidHom)
        (harrisNormOneMatrixMeasure D C hr μ) ↔
      (∀ (g : G₁) (x y : V), ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
        ∀ x y : (FiniteVectors.subrepresentation (harrisNormOneCompactAction D C π)).toSubmodule,
          MemLp (fun g : G₁ => ⟪(x : V), π g (y : V)⟫_ℂ) 2 μ := by
  rw [IsHarrisMatrixDiscreteSeries, matrixCompactAction_comp_chartSymm D C hr]
  constructor
  · rintro ⟨hunitary, hcoeff⟩
    refine ⟨fun g x y => ?_, fun x y => ?_⟩
    · have h := hunitary ((chart hr) g) x y
      change ⟪π ((chart hr).symm ((chart hr) g)) x, π ((chart hr).symm ((chart hr) g)) y⟫_ℂ =
        ⟪x, y⟫_ℂ at h
      simpa only [ContinuousMulEquiv.symm_apply_apply] using h
    · have h := (harrisNormOneMatrixMeasure_memLp_iff D C hr μ
        (fun g : U => ⟪(x : V), π ((chart hr).symm g) (y : V)⟫_ℂ)).mp (hcoeff x y)
      change MemLp
        (fun g : G₁ => ⟪(x : V), π ((chart hr).symm ((chart hr) g)) (y : V)⟫_ℂ) 2 μ at h
      simpa only [ContinuousMulEquiv.symm_apply_apply] using h
  · rintro ⟨hunitary, hcoeff⟩
    refine ⟨fun g => hunitary ((chart hr).symm g), fun x y => ?_⟩
    apply (harrisNormOneMatrixMeasure_memLp_iff D C hr μ
      (fun g : U => ⟪(x : V), π ((chart hr).symm g) (y : V)⟫_ℂ)).mpr
    change MemLp
      (fun g : G₁ => ⟪(x : V), π ((chart hr).symm ((chart hr) g)) (y : V)⟫_ℂ) 2 μ
    simpa only [ContinuousMulEquiv.symm_apply_apply] using hcoeff x y

variable {D C}

private theorem toNormOne_toMatrix_action
    (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (S : HarrisMatrixRealRepresentation.{u,h} n I d) :
    ((S.toNormOne (D := D) (C := C) hr).toMatrix hr).action = S.action := by
  apply MonoidHom.ext
  intro g
  change S.action ((chart hr) ((chart hr).symm g)) = S.action g
  rw [ContinuousMulEquiv.apply_symm_apply]

private theorem toMatrix_isEquivalent_iff (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    (R S : NormOneRealRepresentation.{u,v,w,h} D C hr) :
    (R.toMatrix hr).IsEquivalent (S.toMatrix hr) ↔ R.IsEquivalent S := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun g x => ?_⟩
    have h := he ((chart hr) g) x
    change e (R.action ((chart hr).symm ((chart hr) g)) x) =
      S.action ((chart hr).symm ((chart hr) g)) (e x) at h
    rw [ContinuousMulEquiv.symm_apply_apply] at h
    exact h
  · rintro ⟨e, he⟩
    exact ⟨e, fun g x => he ((chart hr).symm g) x⟩

variable (D C)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "coeff" => (coefficientDualLie D ρ).comp (normOneLieInclusion D C)
local notation "μₘ" => harrisNormOneMatrixMeasure D C
local notation "χₘ" => harrisNormOneMatrixCentralCharacter D C

private theorem toMatrix_isPacketMember
    (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ)
    (R : NormOneRealRepresentation.{u,v,w,h} D C hr)
    (hR : IsNormOnePacketMember D C ρ μ χ R) :
    IsHarrisMatrixPacketMember n I d (μₘ hr μ) (χₘ hr χ⁻¹) coeff (R.toMatrix hr) := by
  refine ⟨(matrixDiscreteSeries_comp_chartSymm_iff D C hr μ R.action).mpr hR.1,
    (harrisNormOneMatrixCentralCharacter_iff D C hr χ⁻¹ R.action).mp hR.2.1, ?_⟩
  exact (finiteLieOfEq_hasCommonInfinitesimalCharacter_iff
    (matrixCompactAction_comp_chartSymm D C hr R.action).symm coeff R.lie).mpr hR.2.2

private theorem toNormOne_isPacketMember
    (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ)
    (S : HarrisMatrixRealRepresentation.{u,h} n I d)
    (hS : IsHarrisMatrixPacketMember n I d (μₘ hr μ) (χₘ hr χ⁻¹) coeff S) :
    IsNormOnePacketMember D C ρ μ χ (S.toNormOne hr) := by
  let R := S.toNormOne (D := D) (C := C) hr
  have hπ : R.action.comp (chart hr).symm.toMonoidHom = S.action :=
    toNormOne_toMatrix_action hr S
  refine ⟨(matrixDiscreteSeries_comp_chartSymm_iff D C hr μ R.action).mp ?_,
    (harrisNormOneMatrixCentralCharacter_iff D C hr χ⁻¹ R.action).mpr ?_, ?_⟩
  · rw [hπ]
    exact hS.1
  · change ∀ (z : Subgroup.center U) (x : S.Space),
      (R.action.comp (chart hr).symm.toMonoidHom) z.val x = (χₘ hr χ⁻¹ z : ℂ) • x
    rw [hπ]
    exact hS.2.1
  · exact (finiteLieOfEq_hasCommonInfinitesimalCharacter_iff
      (normOneCompactAction_comp_chart D C hr S.action).symm coeff S.lie).mpr hS.2.2

/-- The norm-one packet and the signature unitary matrix packet have equivalent
types of bounded equivalence classes at the transported tests. -/
def HarrisNormOneMatrixPacketComparisonStatement : Prop :=
  ∀ (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ),
    Nonempty (HarrisNormOnePacketClasses.{u,v,w,a,h} D C ρ hr μ χ ≃
      HarrisMatrixPacketClasses.{u,a,h} n I d (μₘ hr μ) (χₘ hr χ⁻¹) coeff)

set_option maxHeartbeats 800000 in
theorem harrisNormOneMatrixPacketComparison :
    HarrisNormOneMatrixPacketComparisonStatement.{u,v,w,a,h} D C ρ := by
  intro hr μ χ
  let NormOne := {R : NormOneRealRepresentation.{u,v,w,h} D C hr //
    IsNormOnePacketMember D C ρ μ χ R}
  let MatrixReal := {S : HarrisMatrixRealRepresentation.{u,h} n I d //
    IsHarrisMatrixPacketMember n I d (μₘ hr μ) (χₘ hr χ⁻¹) coeff S}
  let toMatrix : NormOne → MatrixReal := fun R =>
    ⟨R.val.toMatrix hr, toMatrix_isPacketMember D C ρ hr μ χ R.val R.property⟩
  let f : HarrisNormOnePacketClasses.{u,v,w,a,h} D C ρ hr μ χ →
      HarrisMatrixPacketClasses.{u,a,h} n I d (μₘ hr μ) (χₘ hr χ⁻¹) coeff :=
    Quotient.map toMatrix fun R S hrs => (toMatrix_isEquivalent_iff hr R.val S.val).mpr hrs
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro R S hrs
    exact Quotient.sound ((toMatrix_isEquivalent_iff hr R.val S.val).mp (Quotient.exact hrs))
  · intro q
    refine Quotient.inductionOn q ?_
    intro S
    let R : NormOne := ⟨S.val.toNormOne hr, toNormOne_isPacketMember D C ρ hr μ χ S.val S.property⟩
    refine ⟨Quotient.mk _ R, Quotient.sound ?_⟩
    change (R.val.toMatrix hr).IsEquivalent S.val
    refine ⟨ContinuousLinearEquiv.refl ℂ S.val.Space, fun g x => ?_⟩
    change ((S.val.toNormOne (D := D) (C := C) hr).toMatrix hr).action g x = S.val.action g x
    rw [toNormOne_toMatrix_action]
    rfl

end Langlands.Shimura.KottwitzReal
