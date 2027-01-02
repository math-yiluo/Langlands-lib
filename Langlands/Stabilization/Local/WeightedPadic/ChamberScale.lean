import Langlands.Stabilization.Local.WeightedPadic.ChamberFactors
import Langlands.Stabilization.Local.WeightedPadic.PhaseDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Bounds and shifts of products of phase polynomials -/

noncomputable section
open Classical Polynomial Filter Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open Spectral GMFamily TwistPolynomial

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {S : Set (RealTorus Λ)} {f : RealTorus Λ → ℂ}

theorem TorusUnit.inv_pole (hf : TorusUnit S f) : PoleFreeOn S (fun s => (f s)⁻¹) := by
  obtain ⟨p,q,hn,he⟩ := hf
  refine ⟨q,p,fun t => (hn t).1,fun s hs => ?_⟩
  have h0 := right_ne_zero_of_mul (show laurent q (fun x => phase x s) * f s ≠ 0 by
    rw [← he s hs]; exact (hn s).1)
  rw [he s hs,smul_eq_mul,mul_inv_cancel_right₀ h0]

theorem TorusUnit.bound (hl : FullLattice Λ) (hf : TorusUnit S f) : ∃ M : ℝ, ∀ s ∈ S, ‖f s‖ ≤ M := by
  have : CompactSpace (RealTorus Λ) := hl.compact
  obtain ⟨p,q,hn,he⟩ := hf
  have hc := (continuous_imaginary p).div (continuous_imaginary q) (fun t => (hn t).2)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M,fun s hs => ?_⟩
  simpa only [Pi.div_apply,he s hs,mul_div_cancel_left₀ _ (hn s).2] using hM s trivial

namespace ChamberScalar

variable {B : Type*} (g : B → Λ) (d : B → ℂ[X])

def scale (P : Finset B) (s : RealTorus Λ) : ℂ := ∏ β ∈ P, (d β).eval (phase (g β) s)

omit [Module ℝ E] in
theorem scale_finite (P : Finset B) :
    FiniteExpansion (fun z : ComplexTwist Λ => ∏ β ∈ P, (d β).eval (twistValues z (g β))) := by
  induction P using Finset.induction_on with
  | empty => simpa using (FiniteExpansion.const (Λ := Λ) (1 : ℂ))
  | @insert β P h ih =>
    simp only [Finset.prod_insert h]
    exact (Wall.eval_finite (g β) (d β)).smul ih

theorem continuous_scale (P : Finset B) : Continuous (scale g d P) :=
  continuous_finsetProd _ (fun β _ => (d β).continuous.comp (phase_continuous (g β)))

theorem scale_bound {b : RealTorus Λ → ℂ} {P : Finset B} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {J : RealTorus Λ → V} (hl : FullLattice Λ)
    (hu : TorusUnit S (fun s => scale g d P s ^ 2 * b s))
    {C : ℝ} (hc : 0 < C) (hb : ∀ s ∈ S, ‖J s‖ ^ 2 ≤ C * ‖b s‖) :
    ∃ M : ℝ, ∀ s ∈ S, ‖scale g d P s • J s‖ ≤ M := by
  obtain ⟨M,hM⟩ := hu.bound hl
  refine ⟨Real.sqrt (C * M),fun s hs => Real.le_sqrt_of_sq_le ?_⟩
  rw [norm_smul,mul_pow]
  calc
    _ ≤ ‖scale g d P s‖ ^ 2 * (C * ‖b s‖) := mul_le_mul_of_nonneg_left (hb s hs) (sq_nonneg _)
    _ = C * ‖scale g d P s ^ 2 * b s‖ := by rw [norm_mul,norm_pow]; ring
    _ ≤ C * M := mul_le_mul_of_nonneg_left (hM s hs) hc.le

private theorem shift_factor (p : ℂ[X]) (z : ℂ) (c : ℝ) (hn : p.eval z ≠ 0) :
    ∃ f : ℝ → ℂ, f 0 = 1 ∧ DifferentiableAt ℝ f 0 ∧
      ∀ t : ℝ, (p.eval (z * Complex.exp (↑(c * t) * Complex.I)))⁻¹ = (p.eval z)⁻¹ * f t := by
  let w (t : ℝ) := z * Complex.exp (↑(c * t) * Complex.I)
  have hw : w 0 = z := by simp [w]
  refine ⟨fun t => p.eval z / p.eval (w t), by simp only [hw,div_self hn], ?_,fun t => ?_⟩
  · have hd : DifferentiableAt ℝ w 0 := by unfold w; fun_prop
    apply DifferentiableAt.div (by fun_prop) ((p.differentiableAt.restrictScalars ℝ).comp 0 hd)
    simpa only [Function.comp_apply,hw] using hn
  · change (p.eval (w t))⁻¹ = (p.eval z)⁻¹ * (p.eval z / p.eval (w t))
    rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

end ChamberScalar

namespace RationalChambers
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer ChamberScalar
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {C : RationalChambers L e R a}
  {g : B → Λ} {d : B → ℂ[X]}

theorem scale_shift (hd : ∀ β ∈ R, (∃ c : ℝ, C.realize (g β).val = c • restrictedRoot a β) ∧
    ∀ s ∈ S, (d β).eval (phase (g β) s) ≠ 0) (s : RealTorus Λ) (hs : s ∈ S) :
    ∃ f : B → ℝ → ℂ, (∀ β ∈ R, f β 0 = 1 ∧ DifferentiableAt ℝ (f β) 0) ∧
      ∀ᶠ l in 𝓝 (0 : StrongDual ℝ a), ∀ P ∈ parabolics R a,
        (scale g d P (s + C.shift l))⁻¹ = (scale g d P s)⁻¹ *
          ∏ β ∈ R, if β ∈ P then f β (l (restrictedRoot a β)) else 1 := by
  have aux (β : B) (hβ : β ∈ R) : ∃ f : ℝ → ℂ, f 0 = 1 ∧ DifferentiableAt ℝ f 0 ∧
      ∀ l : StrongDual ℝ a, ((d β).eval (phase (g β) (s + C.shift l)))⁻¹ =
        ((d β).eval (phase (g β) s))⁻¹ * f (l (restrictedRoot a β)) := by
    obtain ⟨c,hc⟩ := (hd β hβ).1
    obtain ⟨f,hf,hf',he⟩ := shift_factor (d β) _ c ((hd β hβ).2 s hs)
    refine ⟨f,hf,hf',fun l => ?_⟩
    simp only [phase_add,shift,phase_mk,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
      LinearEquiv.coe_coe,hc,map_smul,smul_eq_mul]
    exact he _
  choose! f hf using aux
  refine ⟨f,fun β hβ => ⟨(hf β hβ).1,(hf β hβ).2.1⟩,Eventually.of_forall (fun l P hP => ?_)⟩
  have hsub : P ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  rw [Finset.prod_ite_mem,Finset.inter_eq_right.mpr hsub,scale,scale,← Finset.prod_inv_distrib,
    ← Finset.prod_inv_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun β hβ => (hf β (hsub hβ)).2.2 l)

end RationalChambers
end Langlands.Stabilization.Local.WeightedPadic
