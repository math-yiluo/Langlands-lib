import Langlands.Shimura.PEL.HarrisKottwitzMatrixProductLie
import Langlands.Shimura.PEL.HarrisKottwitzMatrixEligibleType

/-! # The differentiated product action under a bounded intertwiner -/

noncomputable section

open Langlands.Archimedean Langlands.FiniteVectors
open scoped BigOperators Matrix

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u h

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)
  (T : HarrisMatrixRealRepresentation.{0,h} n Unit ()) {m : ℕ}
  (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)
  (dτ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "pr" => harrisFactorProjection n d
local notation "prL" => harrisFactorLieProjection n d
local notation "eU" => harrisMatrixUnitaryProductEquiv n d
local notation "H" => PiLp 2 (fun _ : Fin m => T.Space)
local notation "α" => harrisMatrixProductAction n d T τ
local notation "κH" => harrisMatrixCompactAction n I d α
local notation "Hfin" => (FiniteVectors.subrepresentation κH).toSubmodule
local notation "Tfin" =>
  (FiniteVectors.subrepresentation (harrisMatrixCompactAction n Unit () T.action)).toSubmodule
local notation "Φ" => harrisMatrixProductFiniteEquiv n d T τ
local notation "π" => harrisMatrixProductLie n d T τ dτ

private theorem product_hasDerivAt
    (hτd : ∀ (Y : L) (hY : Y ∈ harrisUnitaryRealForm n I d) (i j : Fin m),
      HasDerivAt (fun t => τ ((eU).symm (harrisUnitaryExpCurve Y hY t)).2 i j) (dτ Y i j) 0)
    (Y : L) (hY : Y ∈ harrisUnitaryRealForm n I d) (x : Hfin) :
    HasDerivAt (fun t => α (harrisUnitaryExpCurve Y hY t) (x : H)) (π Y x : H) 0 := by
  let γ := harrisUnitaryExpCurve Y hY
  have hγ0 : γ 0 = 1 := (isHarrisUnitaryTangent_expCurve Y hY).1
  have hcoord (j : Fin m) : HasDerivAt (fun t => T.action (pr (γ t)) ((x : H) j))
      (T.lie (prL Y) (Φ x j) : T.Space) 0 := by
    have h := T.differentiates (prL Y) (harrisMatrixProjection_realForm n d hY) (Φ x j)
    simp_rw [← harrisMatrixProjection_exp n d Y hY] at h
    exact h
  have hsum (i : Fin m) := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    (hτd Y hY i j).smul (hcoord j)
  have h := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_pi.mpr hsum)
  have hfun : (fun t : ℝ => α (γ t) (x : H)) =
      (WithLp.toLp 2 ∘ fun t i => ∑ j, τ ((eU).symm (γ t)).2 i j •
        T.action (pr (γ t)) ((x : H) j)) := by
    funext t
    ext i
    exact harrisMatrixProductAction_apply n d T τ (γ t) (x : H) i
  refine (HasDerivAt.congr_deriv h ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => congrFun hfun t)
  ext i
  change (∑ j, (τ ((eU).symm (γ 0)).2 i j • (T.lie (prL Y) (Φ x j) : T.Space) +
      dτ Y i j • T.action (pr (γ 0)) ((x : H) j))) = ((π Y x : Hfin) : H) i
  rw [← harrisMatrixProductFiniteEquiv_coe, harrisMatrixProductFinite_coord_lie,
    hγ0, map_one, map_one, Prod.snd_one, map_one, Finset.sum_add_distrib]
  simp [Matrix.one_apply, harrisMatrixProductFiniteEquiv_coe]

variable (R : HarrisMatrixRealRepresentation.{u,h} n I d)

local notation "κR" => harrisMatrixCompactAction n I d R.action
local notation "Rfin" => (FiniteVectors.subrepresentation κR).toSubmodule

/-- A bounded product intertwiner identifies the full compact-finite Lie action with
the sum of the distinguished action in each coordinate and the complement matrix action. -/
def HarrisMatrixProductFiniteIntertwinerStatement : Prop :=
  (∀ (Y : L) (hY : Y ∈ harrisUnitaryRealForm n I d) (i j : Fin m),
      HasDerivAt (fun t => τ ((eU).symm (harrisUnitaryExpCurve Y hY t)).2 i j) (dτ Y i j) 0) →
  ∀ (e : H ≃L[ℂ] R.Space), (∀ g : U, ∀ x : H, e (α g x) = R.action g (e x)) →
    ∃ f : Rfin ≃ₗ[ℂ] (Fin m → Tfin), ∀ (Y : L) (x : Rfin) (i : Fin m),
      f (R.lie Y x) i = T.lie (prL Y) (f x i) + ∑ j, dτ Y i j • f x j

theorem exists_harrisMatrixProductFiniteIntertwiner :
    HarrisMatrixProductFiniteIntertwinerStatement n d T τ dτ R := by
  intro hτd e he
  let E : Representation.IntertwiningMap κH κR :=
    ⟨e.toLinearEquiv.toLinearMap, fun k => LinearMap.ext (he k.val)⟩
  have hmem (x : H) : e x ∈ Rfin ↔ x ∈ Hfin :=
    isFiniteVector_map_iff E e.injective x
  have hmap : (Hfin).map e.toLinearEquiv.toLinearMap = Rfin := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    constructor
    · rintro ⟨z, hz, hez⟩
      have hzx : z = x := e.injective hez
      exact (hmem x).mpr (hzx ▸ hz)
    · intro hx
      exact ⟨x, (hmem x).mp hx, rfl⟩
  let f := e.toLinearEquiv.ofSubmodules Hfin Rfin hmap
  have hreal (Y : L) (hY : Y ∈ harrisUnitaryRealForm n I d) (x : Hfin) :
      f (π Y x) = R.lie Y (f x) := by
    apply Subtype.ext
    have hleft := (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (product_hasDerivAt n d T τ dτ hτd Y hY x)
    have hright := R.differentiates Y hY (f x)
    have heq : (fun t => R.action (harrisUnitaryExpCurve Y hY t) (f x : R.Space)) =ᶠ[nhds 0]
        ((e.toContinuousLinearMap.restrictScalars ℝ) ∘
          fun t => α (harrisUnitaryExpCurve Y hY t) (x : H)) :=
      Filter.Eventually.of_forall fun t => (he (harrisUnitaryExpCurve Y hY t) x).symm
    exact (hleft.congr_of_eventuallyEq heq).unique hright
  have hlie (Y : L) (x : Hfin) : f (π Y x) = R.lie Y (f x) := by
    obtain ⟨Y₁, Y₂, h₁, h₂, rfl⟩ := exists_harrisMatrixRealForm_decomposition n d Y
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hreal _ h₁, hreal _ h₂]
  refine ⟨f.symm.trans Φ, fun Y x i => ?_⟩
  change Φ (f.symm (R.lie Y x)) i = _
  have hx : f.symm (R.lie Y x) = π Y (f.symm x) :=
    f.injective (by rw [f.apply_symm_apply, hlie, f.apply_symm_apply])
  rw [hx, harrisMatrixProductFinite_coord_lie]
  rfl

end Langlands.Shimura.KottwitzReal
