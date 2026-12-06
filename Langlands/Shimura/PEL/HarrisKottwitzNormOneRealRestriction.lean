import Langlands.Shimura.PEL.HarrisKottwitzNormOneRealRepresentation

/-! # Restriction of a Harris Hilbert realization to the norm-one group -/

noncomputable section

open NumberField Algebra Langlands.Archimedean
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h k l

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
local notation "σR" => (σ).baseChange ℝ
local notation "σm" => harrisArchimedeanInvolution n I d
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K" => D.archimedeanCentralizer C
local notation "K₁" => harrisUnitaryCompact n I d
local notation "L₁" => HarrisUnitaryLieAlgebra n I
local notation "φ" => D.complexLieChartEquiv C
local notation "ι" => harrisNormOnePairInclusion D C
local notation "e" => D.realMatrixEquiv C
local notation "𝔲₀" => ((σR).lieMultiplierHom D.injective_algebraMap_real).ker

/-- Every direction in the real signature unitary Lie algebra comes from an
actual multiplier-zero direction. -/
theorem exists_harrisNormOneLieDirection_eq (Y : L₁) (hY : Y ∈ harrisUnitaryRealForm n I d) :
    ∃ X : 𝔲₀, harrisNormOneLieDirection D C X = Y := by
  let b : B := (e).symm Y.matrices
  have hb : b + (σR) b = 0 := by
    apply (e).injective
    rw [map_add, D.realMatrixEquiv_involution C, map_zero]
    change (e) ((e).symm Y.matrices) + (σm) ((e) ((e).symm Y.matrices)) = 0
    rw [AlgEquiv.apply_symm_apply]
    exact hY
  let X : D.realLieAlgebra :=
    ⟨b, 0, by rw [hb, map_zero]⟩
  have hX : X ∈ 𝔲₀ :=
    ((σR).mem_lieMultiplierHom_ker_iff D.injective_algebraMap_real X).mpr hb
  refine ⟨⟨X, hX⟩, HarrisUnitaryLieAlgebra.ext ?_⟩
  exact (e).apply_symm_apply Y.matrices

theorem harrisNormOnePairInclusion_lieDirection (X : 𝔲₀) :
    (ι).lieHom (harrisNormOneLieDirection D C X) = (1 : ℂ) ⊗ₜ[ℝ] X.val := by
  apply (φ).injective
  change (φ) ((φ).symm (harrisUnitaryLieInclusion n I _)) = (φ) ((1 : ℂ) ⊗ₜ[ℝ] X.val)
  rw [LieEquiv.apply_symm_apply, D.complexLieChartEquiv_tmul C, one_smul]
  have hν : (σR).lieMultiplier D.injective_algebraMap_real X.val = 0 := X.property
  rw [hν, Complex.ofReal_zero]
  rfl

private def extendCompactMatrixTest (hn : 0 < n) (ψ : positiveRealScalars →* ℂˣ)
    {m : ℕ} (η : K₁ →* Matrix (Fin m) (Fin m) ℂ) : K →* Matrix (Fin m) (Fin m) ℂ where
  toFun k := (ψ (harrisCompactScalar D C k) : ℂ) • η (harrisCompactProjection D C hn k)
  map_one' := by simp
  map_mul' _ _ := by simp only [_root_.map_mul, Units.val_mul, smul_mul_smul_comm]

/-- Admissibility for the extended action implies admissibility for its
norm-one matrix stabilizer action. -/
theorem normOneAdmissible_of_extend {V : Type h}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* (V →L[ℂ] V))
    (hχ : Continuous χ)
    (hπ : Langlands.Archimedean.IsAdmissible (extendNormOneAction σ χ π) K) :
    IsAdmissibleGKModule (harrisNormOneCompactAction D C π) := by
  let : Module.Finite ℚ A := D.finite_rat
  have hn : 0 < n := Nat.zero_lt_of_lt D.rank_gt_one
  intro m η hη
  let ψ := positiveScalarCharacter σ χ
  let η' := extendCompactMatrixTest D C hn ψ η
  have hη' : Continuous η' := by
    exact (Units.continuous_val.comp
      ((continuous_positiveScalarCharacter σ hχ).comp (continuous_harrisCompactScalar D C))).smul
      (hη.comp (continuous_harrisCompactProjection D C hn))
  have := hπ m η' hη'
  let T : gkIntertwiners (harrisNormOneCompactAction D C π) m η →ₗ[ℂ]
      Langlands.Archimedean.intertwiners (extendNormOneAction σ χ π) K m η' :=
    Submodule.inclusion (by
      intro f hf k x
      change f (Matrix.mulVec ((ψ (harrisCompactScalar D C k) : ℂ) •
        η (harrisCompactProjection D C hn k)) x) =
        extendNormOneAction σ χ π k.val (f x)
      rw [Matrix.smul_mulVec, map_smul, hf, extendNormOneAction_stabilizer_apply]
      rfl)
  exact Module.Finite.of_injective T (Submodule.inclusion_injective _)

private theorem isGKModule_of_equal_submodules
    {K' : Type k} [Group K'] [TopologicalSpace K']
    {L : Type l} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K' L}
    {V : Type h} [AddCommGroup V] [Module ℂ V] {S T : Submodule ℂ V}
    {ρ : Representation ℂ K' S} {τ : Representation ℂ K' T}
    (h : S = T) (he : ∀ k x, LinearEquiv.ofEq S T h (ρ k x) = τ k (LinearEquiv.ofEq S T h x))
    {ξ : L →ₗ⁅ℂ⁆ Module.End ℂ T} (hGK : P.IsGKModule τ ξ) :
    P.IsGKModule ρ ((LinearEquiv.ofEq S T h).symm.lieConj.toLieHom.comp ξ) := by
  subst T
  have hρ : ρ = τ := MonoidHom.ext fun k => LinearMap.ext <| by
    simpa only [LinearEquiv.ofEq_rfl, LinearEquiv.refl_apply] using he k
  subst τ
  have hξ : (LinearEquiv.ofEq S S rfl).symm.lieConj.toLieHom.comp ξ = ξ := by
    ext X x
    rfl
  rw [hξ]
  exact hGK

namespace RealRepresentation

variable {D C}

/-- Restriction of the bounded action to the actual norm-one group. -/
abbrev restrictNormOneAction (P : RealRepresentation.{u,v,w,h} D C) :
    G₁ →* (P.Space →L[ℂ] P.Space) :=
  P.action.comp (normOne σ).subtype

/-- Restrict a full Hilbert realization of a continuous central character to
the norm-one group and its signature unitary Lie chart. -/
def restrictNormOne (P : RealRepresentation.{u,v,w,h} D C) (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (χ : Subgroup.center G →* ℂˣ) (hχ : Continuous χ)
    (hP : HasCentralCharacter σ P.linearAction χ) : NormOneRealRepresentation.{u,v,w,h} D C hr := by
  have hn : 0 < n := Nat.zero_lt_of_lt D.rank_gt_one
  let π := P.restrictNormOneAction
  let τ := harrisNormOneCompactAction D C π
  let S := (FiniteVectors.subrepresentation τ).toSubmodule
  let T := P.finitePart.toSubmodule
  have hπ : extendNormOneAction σ χ π = P.action := extendNormOneAction_eq σ P.action hP
  have hST : S = T := by
    have h := finitePart_extendNormOneAction D C χ π hn
    change (FiniteVectors.subrepresentation
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
        ((extendNormOneAction σ χ π).comp (K).subtype))).toSubmodule = S at h
    rw [hπ] at h
    exact h.symm
  let f : S ≃ₗ[ℂ] T := LinearEquiv.ofEq S T hST
  let ρ := P.compactAction.comp (ι).groupHom
  let ξ := P.lie.comp (ι).lieHom
  have hK (k : K₁) (x : S) : f (FiniteVectors.representation τ k x) = ρ k (f x) :=
    Subtype.ext rfl
  have hGK := harrisNormOneGKRestriction D C P.compactAction P.lie P.isGKModule
  refine
    { Space := P.Space
      action := π
      continuous_action := ?_
      irreducible := (isTopologicallyIrreducible_extendNormOneAction_iff σ χ π).mp (hπ ▸ P.irreducible)
      admissible := normOneAdmissible_of_extend D C χ π hχ (hπ ▸ P.admissible)
      lie := f.symm.lieConj.toLieHom.comp ξ
      isGKModule := isGKModule_of_equal_submodules hST hK hGK
      differentiates := ?_ }
  · exact P.continuous_action.comp (continuous_subtype_val.prodMap continuous_id)
  · intro Y hY x
    obtain ⟨X, rfl⟩ := exists_harrisNormOneLieDirection_eq D C Y hY
    change HasDerivAt
      (fun t : ℝ => π ((harrisNormOneGroupChart D C hr).symm
        (harrisUnitaryExpCurve (harrisNormOneLieDirection D C X) hY t)) (x : P.Space))
      (P.lie ((ι).lieHom (harrisNormOneLieDirection D C X)) (f x) : P.Space) 0
    rw [harrisNormOnePairInclusion_lieDirection]
    convert P.differentiates X.val (f x) using 1
    funext t
    rw [← harrisNormOneGroupChart_pointsExp D C hr, MulEquiv.symm_apply_apply]
    rfl

end RealRepresentation

variable {D C}

/-- At a continuous central character, the underlying norm-one action of a
full Hilbert realization carries the norm-one differentiable realization. -/
def HarrisNormOneRealRepresentationRestrictionStatement
    (P : RealRepresentation.{u,v,w,h} D C) (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (χ : Subgroup.center G →* ℂˣ) : Prop :=
  Continuous χ →
  HasCentralCharacter σ P.linearAction χ →
  ∃ (R : NormOneRealRepresentation.{u,v,w,h} D C hr) (f : P.Space ≃L[ℂ] R.Space),
    ∀ (g : G₁) x, f (P.action g.val x) = R.action g (f x)

theorem harrisNormOneRealRepresentationRestriction
    (P : RealRepresentation.{u,v,w,h} D C) (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (χ : Subgroup.center G →* ℂˣ) :
    HarrisNormOneRealRepresentationRestrictionStatement P hr χ := by
  intro hχ hP
  exact ⟨P.restrictNormOne hr χ hχ hP, ContinuousLinearEquiv.refl ℂ P.Space, fun _ _ => rfl⟩

end Langlands.Shimura.KottwitzReal
