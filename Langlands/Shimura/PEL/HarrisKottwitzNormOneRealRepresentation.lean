import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbert
import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbertDerivative

/-! # Extension of a norm-one Hilbert realization for the Harris signatures -/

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
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K" => D.archimedeanCentralizer C
local notation "K₁" => harrisUnitaryCompact n I d
local notation "L₁" => HarrisUnitaryLieAlgebra n I
local notation "P₁" => harrisUnitaryStabilizerPair n I d
local notation "sK" => harrisNormOneCompactAction D C

/-- A norm-one Hilbert realization with the differentiated action on its
finite vectors for the signature unitary compact subgroup. -/
structure NormOneRealRepresentation (hr : 3 ≤ n ∨ ∃ i, i ≠ d) where
  /-- The Hilbert space of the norm-one action. -/
  Space : Type h
  /-- Its normed additive group. -/
  [normedAddCommGroup : NormedAddCommGroup Space]
  /-- The complex inner product giving the norm. -/
  [innerProductSpace : InnerProductSpace ℂ Space]
  /-- Completeness for the induced norm. -/
  [completeSpace : CompleteSpace Space]
  /-- The norm-one group action by bounded operators. -/
  action : G₁ →* (Space →L[ℂ] Space)
  continuous_action : IsContinuousRepresentation action
  irreducible : IsTopologicallyIrreducible action
  admissible : IsAdmissibleGKModule (sK action)
  lie : L₁ →ₗ⁅ℂ⁆ Module.End ℂ (FiniteVectors.subrepresentation (sK action)).toSubmodule
  isGKModule : (P₁).IsGKModule (FiniteVectors.representation (sK action)) lie
  differentiates (Y : L₁) (hY : Y ∈ harrisUnitaryRealForm n I d)
      (x : (FiniteVectors.subrepresentation (sK action)).toSubmodule) :
    HasDerivAt
      (fun t : ℝ => action ((harrisNormOneGroupChart D C hr).symm
        (harrisUnitaryExpCurve Y hY t)) (x : Space))
      (lie Y x : Space) 0

attribute [instance] NormOneRealRepresentation.normedAddCommGroup
  NormOneRealRepresentation.innerProductSpace NormOneRealRepresentation.completeSpace

/-- Transport a Harish-Chandra Lie action along a compact intertwining equivalence. -/
theorem isGKModule_of_equiv
    {K' : Type k} [Group K'] [TopologicalSpace K']
    {L : Type l} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K' L}
    {V W : Type h} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ K' V} {τ : Representation ℂ K' W}
    (e : V ≃ₗ[ℂ] W) (he : ∀ k x, e (ρ k x) = τ k (e x))
    {ξ : L →ₗ⁅ℂ⁆ Module.End ℂ W} (hGK : P.IsGKModule τ ξ) :
    P.IsGKModule ρ (e.symm.lieConj.toLieHom.comp ξ) := by
  have hLie (X : L) (x : V) :
      (e.symm.lieConj.toLieHom.comp ξ) X x = e.symm (ξ X (e x)) := rfl
  have hK (k : K') (x : V) : e.symm (τ k (e x)) = ρ k x := by
    rw [← he, LinearEquiv.symm_apply_apply]
  obtain ⟨hfin, hcont, hderiv, hcov⟩ := hGK
  refine ⟨fun x => ?_, fun x ℓ => ?_, fun γ X hγ x ℓ => ?_, fun k X x => ?_⟩
  · let T : ρ.IntertwiningMap τ :=
      { toLinearMap := e.toLinearMap
        isIntertwining' := fun k => LinearMap.ext (he k) }
    exact (FiniteVectors.isFiniteVector_map_iff T e.injective x).mp (hfin (e x))
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, hK] using
      hcont (e x) (ℓ.comp e.symm.toLinearMap)
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, hK, hLie] using
      hderiv γ X hγ (e x) (ℓ.comp e.symm.toLinearMap)
  · apply e.injective
    rw [he, hLie, hLie, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, he, hcov]

variable {D C}

variable {hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished}

namespace NormOneRealRepresentation

variable (R : NormOneRealRepresentation.{u,v,w,h} D C hr)

/-- Extend the norm-one Hilbert realization by a continuous central character
and the derivative of its restriction to the positive scalars. -/
def extend (χ : Subgroup.center G →* ℂˣ) (s : ℂ) (hχ : Continuous χ)
    (hs : HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0) :
    RealRepresentation.{u,v,w,h} D C := by
  letI : Module.Finite ℚ A := D.finite_rat
  have hn : 0 < n := Nat.zero_lt_of_lt D.rank_gt_one
  let ρ := harrisExtendedStabilizerAction D C χ R.action
  let τ := harrisNormOneCompactAction D C R.action
  let S := (FiniteVectors.subrepresentation τ).toSubmodule
  let T := (FiniteVectors.subrepresentation ρ).toSubmodule
  let e : T ≃ₗ[ℂ] S :=
    LinearEquiv.ofEq _ _ (finitePart_extendNormOneAction D C χ R.action hn)
  let ψ := positiveScalarCharacter σ χ
  let ρs := extendNormOneCompactAction D C hn ψ (FiniteVectors.representation τ)
  let ξs := extendNormOneLieAction D C s R.lie
  have hK (k : K) (x : T) : e (FiniteVectors.representation ρ k x) = ρs k (e x) := by
    apply Subtype.ext
    exact congrArg (fun a : Representation ℂ K R.Space => a k (x : R.Space))
      (extendNormOneAction_compactAction D C χ R.action hn)
  have hGK : (D.archimedeanPair C).IsGKModule ρs ξs :=
    harrisNormOneGKExtension D C hn ψ s (FiniteVectors.representation τ) R.lie
      (continuous_positiveScalarCharacter σ hχ) hs R.isGKModule
  refine
    { Space := R.Space
      action := extendNormOneAction σ χ R.action
      continuous_action := isContinuousRepresentation_extendNormOneAction σ hχ R.continuous_action
      irreducible := (isTopologicallyIrreducible_extendNormOneAction_iff σ χ R.action).mpr
        R.irreducible
      admissible := isAdmissible_extendNormOneAction D C χ R.action R.admissible
      lie := e.symm.lieConj.toLieHom.comp ξs
      isGKModule := isGKModule_of_equiv e hK hGK
      differentiates := ?_ }
  intro X x
  exact harrisNormOneHilbertDerivative D C hr χ R.action S s R.lie hs R.differentiates X (e x)

end NormOneRealRepresentation

/-- The extension is realized on the same Hilbert space, with the original
norm-one action recovered by restriction. -/
def HarrisNormOneRealRepresentationExtensionStatement
    (R : NormOneRealRepresentation.{u,v,w,h} D C hr)
    (χ : Subgroup.center G →* ℂˣ) (s : ℂ) : Prop :=
  Continuous χ →
  HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0 →
  ∃ (P : RealRepresentation.{u,v,w,h} D C) (e : R.Space ≃L[ℂ] P.Space),
    (∀ g x, e (extendNormOneAction σ χ R.action g x) = P.action g (e x)) ∧
    (∀ (g : G₁) x, e (R.action g x) = P.action g.val (e x))

theorem harrisNormOneRealRepresentationExtension
    (R : NormOneRealRepresentation.{u,v,w,h} D C hr)
    (χ : Subgroup.center G →* ℂˣ) (s : ℂ) :
    HarrisNormOneRealRepresentationExtensionStatement R χ s := by
  intro hχ hs
  refine ⟨R.extend χ s hχ hs, ContinuousLinearEquiv.refl ℂ R.Space, fun _ _ => rfl, ?_⟩
  intro g x
  change R.action g x = extendNormOneAction σ χ R.action g.val x
  rw [extendNormOneAction_apply_normOne]

end Langlands.Shimura.KottwitzReal
