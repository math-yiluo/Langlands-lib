import Langlands.Endoscopy.Cover.SignedGaugeProducts
import Langlands.Endoscopy.Cover.ChiComparisonWitness

/-! # The Tits cocycles and their continuous changes of gauge -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality
open NormalizedTwoCocycle
open scoped Classical

universe u v

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R)

theorem titsValue_locallyConstant (hact : IsLocallyConstant D.act) (p : D.Gauge) :
    IsLocallyConstant (D.titsValue p) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  have h₁ : Continuous (fun y : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => y.1⁻¹) := continuous_fst.inv
  have h₂ : Continuous (fun y : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => (y.1 * y.2)⁻¹) :=
    (continuous_fst.mul continuous_snd).inv
  filter_upwards [(hact.comp_continuous h₁).eventually_eq x,
    (hact.comp_continuous h₂).eventually_eq x] with y hy hz
  simp only [Function.comp_apply] at hy hz
  simp only [titsValue, hy, hz]

theorem gaugeChange_locallyConstant (hact : IsLocallyConstant D.act) (p q : D.Gauge) :
    IsLocallyConstant (D.gaugeChange p q) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  filter_upwards [(hact.comp_continuous continuous_inv).eventually_eq x] with y hy
  simp only [Function.comp_apply] at hy
  simp only [gaugeChange, hy]

/-- The normalized cocycle system obtained from the labeled signed set. -/
def titsSystem (hact : IsLocallyConstant D.act) : D.TitsSystem where
  cocycle p := (TwoCocycle.rep _).symm ⟨D.titsValue p, by
    refine ⟨D.titsValue_locallyConstant hact p, ?_, ?_, ?_⟩
    · intro s
      apply Finset.prod_eq_one
      intro a ha
      obtain ⟨_, h₁, h₂, _⟩ := Finset.mem_filter.mp ha
      simp at h₂
      exact (h₂ h₁).elim
    · intro s
      apply Finset.prod_eq_one
      intro a ha
      obtain ⟨_, _, h₁, h₂⟩ := Finset.mem_filter.mp ha
      simp only [mul_one] at h₂
      exact (h₁ h₂).elim
    · intro s t u m
      exact DFunLike.congr_fun (congrArg (AnalyticDual.character _)
        (D.analyticTits_cocycle p s t u)) (.ofAdd m)⟩
  eval _ := rfl

namespace TitsSystem

variable {D} (P : D.TitsSystem)

theorem lCocycle_eq (p : D.Gauge) (s t : K ≃ₐ[F] K) :
    lCocycle (P.cocycle p) (s, t) = D.analyticTits p s t := by
  change (AnalyticDual.character _).symm (TwoCocycle.eval _ (P.cocycle p) (s, t)) = _
  rw [P.eval]
  rfl

theorem cocycle_sq (p : D.Gauge) : P.cocycle p ^ 2 = 1 := by
  apply (TwoCocycle.rep _).injective
  apply Subtype.ext
  change TwoCocycle.eval _ (P.cocycle p ^ 2) = TwoCocycle.eval (torusAction F K T) 1
  rw [map_pow, P.eval, map_one]
  funext x
  obtain ⟨s, t⟩ := x
  rw [Pi.pow_apply, Pi.one_apply]
  apply (AnalyticDual.character (torusAction F K T)).symm.injective
  rw [map_pow, map_one]
  change D.analyticTits p s t ^ 2 = 1
  have hi : (D.analyticTits p s t)⁻¹ = D.analyticTits p s t := by
    rw [D.analyticTits_eq, D.signProduct_inv]
  have hc := inv_mul_cancel (D.analyticTits p s t)
  rw [hi] at hc
  rw [sq, hc]

theorem differential (p q : D.Gauge) (s t : K ≃ₐ[F] K) :
    lCocycle (P.cocycle p) (s, t) * D.gaugeChange p q (s * t) =
      D.gaugeChange p q s * (s • D.gaugeChange p q t) * lCocycle (P.cocycle q) (s, t) := by
  rw [P.lCocycle_eq, P.lCocycle_eq, D.gaugeChange_differential]

/-- Multiplication by the change cochain on the dual coordinate. -/
def transitionEquiv (hact : IsLocallyConstant D.act) (p q : D.Gauge) :
    P.LGroup p ≃ₜ* P.LGroup q where
  toFun := P.transition p q
  invFun y := ⟨y.left * (D.gaugeChange p q y.right)⁻¹, y.right⟩
  left_inv x := by simp [transition]
  right_inv y := by simp [transition]
  map_mul' x y := by
    apply Extension.ext
    · simp only [transition, Extension.mul_left, Extension.mul_right, smul_mul']
      rw [mul_assoc _ (lCocycle (P.cocycle p) (x.right, y.right)), P.differential]
      ac_rfl
    · rfl
  continuous_toFun := continuous_induced_rng.mpr <|
    ((Extension.continuous_left _).mul ((D.gaugeChange_locallyConstant hact p q).continuous.comp
      (Extension.continuous_right _))).prodMk (Extension.continuous_right _)
  continuous_invFun := continuous_induced_rng.mpr <|
    ((Extension.continuous_left _).mul ((D.gaugeChange_locallyConstant hact p q).continuous.comp
      (Extension.continuous_right _)).inv).prodMk (Extension.continuous_right _)

theorem coherent (hact : IsLocallyConstant D.act) : P.Coherent := by
  refine ⟨P.cocycle_sq, fun p q => ⟨D.gaugeChange_locallyConstant hact p q, P.differential p q⟩,
    fun p q => ⟨P.transitionEquiv hact p q, fun _ => rfl⟩, ?_, ?_⟩
  · intro p x
    simp [transition, D.gaugeChange_self]
  · intro p q r
    obtain ⟨a, ha⟩ := D.gaugeChange_mul p q r
    refine ⟨a, fun x => ?_⟩
    rw [← map_inv]
    apply Extension.ext
    · simp [transition, mul_assoc, ha]
      ac_rfl
    · simp [transition]

end TitsSystem

end CoverDatum

theorem titsSystem : TitsSystemStatement.{u,v} := by
  intro F K _ _ _ T R _ D hact
  exact ⟨D.gauge_nonempty, ⟨D.titsSystem hact⟩, fun P => P.coherent hact⟩

end Langlands.Endoscopy.Cover
