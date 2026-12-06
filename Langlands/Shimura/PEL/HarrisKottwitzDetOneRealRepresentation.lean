import Langlands.Shimura.PEL.HarrisKottwitzDetOneProductCurves
import Langlands.Shimura.PEL.HarrisKottwitzNormOneMatrix
import Langlands.Shimura.PEL.HarrisKottwitzNormOnePacket
import Langlands.Shimura.PEL.HarrisKottwitzProductCoverAdmissibility
import Langlands.Shimura.PEL.HarrisKottwitzProductCoverExtension

/-! # Hilbert realizations for the determinant-one Harris product -/

noncomputable section

open Langlands.Archimedean LieAlgebra.SpecialLinear
open scoped LieAlgebra.Pi

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

section Signature

variable (n : ℕ) (I : Type u) [DecidableEq I] (d : I)

local notation "S" => HarrisDetOneProduct n d

/-- The compact action obtained from a bounded determinant-one action. -/
def harrisDetOneProductCompactAction {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (π : S →* (V →L[ℂ] V)) : Representation ℂ (harrisDetOneProductCompact n d) V :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
    (π.comp (harrisDetOneProductCompact n d).subtype)

/-- A bounded Hilbert realization of the determinant-one product, with its Lie action
on the compact-finite part. -/
structure HarrisDetOneRealRepresentation where
  /-- The Hilbert space of the action. -/
  Space : Type h
  /-- The normed additive group of the realization. -/
  [normedAddCommGroup : NormedAddCommGroup Space]
  /-- The inner product giving the norm. -/
  [innerProductSpace : InnerProductSpace ℂ Space]
  /-- Completeness in the induced norm. -/
  [completeSpace : CompleteSpace Space]
  /-- The bounded group action. -/
  action : S →* (Space →L[ℂ] Space)
  continuous_action : IsContinuousRepresentation action
  irreducible : IsTopologicallyIrreducible action
  admissible : IsAdmissibleGKModule (harrisDetOneProductCompactAction n I d action)
  /-- The complex linear Lie action on the compact-finite vectors. -/
  lie : (I → sl (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ
    (FiniteVectors.subrepresentation (harrisDetOneProductCompactAction n I d action)).toSubmodule
  differentiates (X : HarrisDetOneProductRealLie n d)
      (x : (FiniteVectors.subrepresentation (harrisDetOneProductCompactAction n I d action)).toSubmodule) :
    HasDerivAt (fun t : ℝ => action (harrisDetOneProductExpCurve d X t) (x : Space))
      (lie (fun i => signatureDetOneLieInclusion (harrisPositiveRank n d i) (X i)) x : Space) 0

attribute [instance] HarrisDetOneRealRepresentation.normedAddCommGroup
  HarrisDetOneRealRepresentation.innerProductSpace HarrisDetOneRealRepresentation.completeSpace

variable {n I d}

/-- The compact-finite part of a determinant-one realization. -/
abbrev HarrisDetOneRealRepresentation.finitePart
    (R : HarrisDetOneRealRepresentation.{u,h} n I d) :=
  (FiniteVectors.subrepresentation (harrisDetOneProductCompactAction n I d R.action)).toSubmodule

/-- Bounded Hilbert equivalence of determinant-one realizations. -/
def HarrisDetOneRealRepresentation.IsEquivalent
    (R Q : HarrisDetOneRealRepresentation.{u,h} n I d) : Prop :=
  ∃ e : R.Space ≃L[ℂ] Q.Space, ∀ g x, e (R.action g x) = Q.action g (e x)

theorem HarrisDetOneRealRepresentation.isEquivalent_equivalence :
    Equivalence (IsEquivalent.{u,h} (n := n) (I := I) (d := d)) := by
  refine ⟨fun R => ⟨ContinuousLinearEquiv.refl ℂ R.Space, fun _ _ => rfl⟩, ?_, ?_⟩
  · rintro R Q ⟨e, he⟩
    refine ⟨e.symm, fun g x => e.injective ?_⟩
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  · rintro R Q P ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e.trans f, fun g x => ?_⟩
    change f (e (R.action g x)) = P.action g (f (e x))
    rw [he, hf]

end Signature

section NormOne

open NumberField _root_.Algebra
open scoped Classical

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "K" => harrisUnitaryCompact n I d

variable {hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished}
  (R : NormOneRealRepresentation.{u,v,w,h} D C hr)

local notation "chart" => harrisNormOneMatrixChart D C hr
local notation "π" => R.action.comp (chart).symm.toMonoidHom
local notation "τ" => harrisDetOneProductRestrict π

private theorem harrisNormOneCompactAction_eq_matrix :
    harrisNormOneCompactAction D C R.action =
      ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ((π).comp (K).subtype) := by
  apply MonoidHom.ext
  intro k
  apply LinearMap.ext
  intro x
  change R.action (harrisNormOneCompactHom D C k) x = R.action ((chart).symm k.val) x
  rw [← harrisNormOneMatrixChart_compact D C hr k, ContinuousMulEquiv.symm_apply_apply]

variable (hn : 0 < n) (k : (E →+* ℝ) → ℤ)
  (hs : ∀ (z : (E →+* ℝ) → Circle) (x : R.Space),
    R.action ((harrisNormOneMatrixChart D C hr).symm
      (harrisSignatureCircleScalar n C.distinguished z)) x = harrisScalarPowerCharacter k z • x)

include hn hs in
private theorem finitePart_eq_detOne :
    (FiniteVectors.subrepresentation (harrisDetOneProductCompactAction n I d τ)).toSubmodule =
      (FiniteVectors.subrepresentation (harrisNormOneCompactAction D C R.action)).toSubmodule := by
  rw [harrisNormOneCompactAction_eq_matrix R]
  exact finiteVectorSubmodule_harrisDetOneProductRestrict π hs hn K
    harrisSignatureCircleScalar_mem_compact

/-- Restriction of an actual norm-one Hilbert realization with the prescribed
scalar power character to the determinant-one product. -/
def NormOneRealRepresentation.restrictDetOneProduct : HarrisDetOneRealRepresentation.{u,h} n I d := by
  let T := (FiniteVectors.subrepresentation (harrisDetOneProductCompactAction n I d τ)).toSubmodule
  let W := (FiniteVectors.subrepresentation (harrisNormOneCompactAction D C R.action)).toSubmodule
  let e : T ≃ₗ[ℂ] W := LinearEquiv.ofEq T W (finitePart_eq_detOne R hn k hs)
  have hcont : IsContinuousRepresentation π :=
    R.continuous_action.comp (((chart).symm.continuous.comp continuous_fst).prodMk continuous_snd)
  have hirr : IsTopologicallyIrreducible π := by
    refine ⟨R.irreducible.1, fun J hJ h => R.irreducible.2 J hJ ?_⟩
    intro g x hx
    have hg := h (chart g) x hx
    change (R.action ((chart).symm (chart g))) x ∈ J at hg
    rwa [ContinuousMulEquiv.symm_apply_apply] at hg
  have had : Langlands.Archimedean.IsAdmissible π K := by
    change IsAdmissibleGKModule
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ((π).comp (K).subtype))
    rw [← harrisNormOneCompactAction_eq_matrix R]
    exact R.admissible
  refine
    { Space := R.Space
      action := τ
      continuous_action := (isContinuousRepresentation_harrisDetOneProductRestrict_iff π hs hn
        (continuous_harrisScalarPowerCharacter k)).mpr hcont
      irreducible := (isTopologicallyIrreducible_harrisDetOneProductRestrict_iff π hs hn).mpr hirr
      admissible := (isAdmissible_harrisDetOneProductRestrict_iff K
        harrisSignatureCircleScalar_mem_compact π (harrisScalarPowerCharacter k)
        (continuous_harrisScalarPowerCharacter k) hs hn).mpr had
      lie := e.symm.lieConj.toLieHom.comp (R.lie.comp harrisTracelessLieInclusion)
      differentiates := ?_ }
  intro X x
  have h := R.differentiates_detOneProduct X (e x)
  change HasDerivAt (fun t : ℝ => R.action ((chart).symm
    (harrisSignatureDetOneProductInclusion n d (harrisDetOneProductExpCurve d X t))) (x : R.Space))
      (e.symm (R.lie (harrisDetOneProductLieDirection d X) (e x)) : R.Space) 0
  exact h

theorem NormOneRealRepresentation.restrictDetOneProduct_finitePart :
    (R.restrictDetOneProduct hn k hs).finitePart = R.finitePart :=
  finitePart_eq_detOne R hn k hs

theorem NormOneRealRepresentation.restrictDetOneProduct_commonCharacter_iff
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ξ : (I → sl (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V) :
    HasCommonInfinitesimalCharacter ξ (R.restrictDetOneProduct hn k hs).lie ↔
      HasCommonInfinitesimalCharacter ξ (R.lie.comp harrisTracelessLieInclusion) := by
  let e : (R.restrictDetOneProduct hn k hs).finitePart ≃ₗ[ℂ] R.finitePart :=
    LinearEquiv.ofEq _ _ (finitePart_eq_detOne R hn k hs)
  exact commonCharacter_conj_iff ξ (R.lie.comp harrisTracelessLieInclusion) e.symm

theorem NormOneRealRepresentation.restrictDetOneProduct_isEquivalent_iff
    (Q : NormOneRealRepresentation.{u,v,w,h} D C hr)
    (hs' : ∀ (z : I → Circle) (x : Q.Space),
      Q.action ((chart).symm (harrisSignatureCircleScalar n d z)) x = harrisScalarPowerCharacter k z • x) :
    (R.restrictDetOneProduct hn k hs).IsEquivalent (Q.restrictDetOneProduct hn k hs') ↔
      R.IsEquivalent Q := by
  constructor
  · rintro ⟨e, he⟩
    let π' := Q.action.comp (chart).symm.toMonoidHom
    have h := (harrisDetOneProductRestrict_intertwines_iff π hs hn π' hs'
      e.toLinearEquiv.toLinearMap).mp he
    refine ⟨e, fun g x => ?_⟩
    have hg := h (chart g) x
    change e (R.action ((chart).symm (chart g)) x) =
      Q.action ((chart).symm (chart g)) (e x) at hg
    rw [ContinuousMulEquiv.symm_apply_apply] at hg
    exact hg
  · rintro ⟨e, he⟩
    exact ⟨e, fun g x => he ((chart).symm (harrisSignatureDetOneProductInclusion n d g)) x⟩

end NormOne

end Langlands.Shimura.KottwitzReal
