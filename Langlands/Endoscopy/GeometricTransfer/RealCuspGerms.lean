import Langlands.Endoscopy.GeometricTransfer.RealCuspInversion
import Langlands.Endoscopy.GeometricTransfer.ChamberBump

/-! # Compact equivariant representatives on elliptic coordinate patches -/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealCusp.Coordinates.Patch
open SimultaneousTransfer RayJet
universe u v w t
variable {D : Diagram.{u,v,w}} {m : D.Rows} {X : Coordinates.{u,v,w,t} D m} (P : X.Patch)

/-- A finite group acting in the chart, with the character including the
change of sign from the positive roots. -/
structure Symmetry where
  W : Type
  [group : Group W]
  [finite : Fintype W]
  act : W →* (P.E ≃L[ℝ] P.E)
  χ : W →* ℂˣ
  move : ∀ g, ∀ᶠ x in 𝓝 (0 : P.E), ∀ hx : x ∈ P.R,
    ∃ (hy : act g x ∈ P.R) (a : ℂˣ), X.relate (P.point ⟨x, hx⟩) (P.point ⟨act g x, hy⟩) a ∧
      P.sign (act g x) * (a : ℂ) = (χ g : ℂ) * P.sign x

namespace Symmetry
attribute [local instance] group finite
variable {P} (S : P.Symmetry)

def Transforms (f : P.E → ℂ) : Prop := ∀ g x, f (S.act g x) = (S.χ g : ℂ) * f x

def average (f : P.E → ℂ) (x : P.E) : ℂ :=
  (Fintype.card S.W : ℂ)⁻¹ * ∑ g, ((S.χ g)⁻¹ : ℂˣ).val * f (S.act g x)

theorem transforms_average (f : P.E → ℂ) : S.Transforms (S.average f) := by
  intro g x
  rw [average, average, mul_left_comm (S.χ g : ℂ)]
  congr 1
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight g)
  intro h
  change _ = (S.χ g : ℂ) * (((S.χ (h * g))⁻¹ : ℂˣ).val * f (S.act (h * g) x))
  rw [map_mul, map_mul, mul_inv_rev, Units.val_mul]
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  rfl

theorem average_smooth {f : P.E → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (S.average f) := by
  unfold average
  refine contDiff_const.mul (ContDiff.sum (f := fun g x => ((S.χ g)⁻¹ : ℂˣ).val * f (S.act g x)) ?_)
  exact fun g _ => contDiff_const.mul (hf.comp (S.act g).toContinuousLinearMap.contDiff)

theorem average_agrees {φ : X.P → ℂ} (hφ : X.Covariant φ) {f : P.E → ℂ}
    (hf : ∀ᶠ x in 𝓝 (0 : P.E), x ∈ P.R → f x = P.sign x * P.pull φ x) :
    ∀ᶠ x in 𝓝 (0 : P.E), x ∈ P.R → S.average f x = P.sign x * P.pull φ x := by
  classical
  have he : ∀ᶠ x in 𝓝 (0 : P.E), ∀ g, x ∈ P.R →
      ((S.χ g)⁻¹ : ℂˣ).val * f (S.act g x) = P.sign x * P.pull φ x := by
    apply eventually_all.mpr
    intro g
    have ht := (S.act g).continuous.tendsto 0
    rw [map_zero] at ht
    filter_upwards [ht.eventually hf, S.move g] with x hx hm hr
    obtain ⟨hy, a, ha, hs⟩ := hm hr
    rw [hx hy, pull, pull, dite_eq_left hy, dite_eq_left hr, hφ _ _ _ ha,
      ← mul_assoc (P.sign (S.act g x)), hs, mul_assoc (S.χ g : ℂ),
      ← mul_assoc, Units.inv_mul, one_mul]
  filter_upwards [he] with x hx hr
  have hn : (Fintype.card S.W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [average, fun g => hx g hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn]

variable [FiniteDimensional ℝ P.E]

/-- A compact representative of the signed germ in an arbitrarily small
neighbourhood, with the transformation law holding everywhere. -/
theorem compact {φ : X.P → ℂ} (hφ : X.Covariant φ) (hr : P.Regular φ)
    {U : Set P.E} (hU : U ∈ 𝓝 0) :
    ∃ f : P.E → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧ S.Transforms f ∧
      ∀ᶠ x in 𝓝 (0 : P.E), x ∈ P.R → f x = P.sign x * P.pull φ x := by
  obtain ⟨p, hp, he⟩ := hr
  obtain ⟨r, hr, hu⟩ := nhds_basis_closedBall.mem_iff.mp hU
  have hv : ∀ᶠ z in 𝓝 (0 : P.E), ∀ g, S.act g z ∈ closedBall (0 : P.E) r := by
    apply eventually_all.mpr
    intro g
    have ht := (S.act g).continuous.tendsto 0
    rw [map_zero] at ht
    exact ht (closedBall_mem_nhds _ hr)
  obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hp.and hv)
  let b := dilate (unitBump P.E) s
  have hz (x : P.E) (hx : x ∉ closedBall (0 : P.E) s) : b x = 0 := by
    rw [mem_closedBall, dist_zero_right, not_le] at hx
    exact shrinking_unitBump.off s hs x hx
  have hsm : ContDiff ℝ ∞ (b * p) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ closedBall (0 : P.E) s
    · exact (shrinking_unitBump.smooth s hs).contDiffAt.mul (hsub hx).1
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      rw [Pi.mul_apply, hz y hy, zero_mul]
  have hts : tsupport (S.average (b * p)) ⊆ closedBall (0 : P.E) r := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra h
    apply hx
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g _ => ?_)
    have hn : S.act g x ∉ closedBall (0 : P.E) s := by
      intro hg
      have hh := (hsub hg).2 g⁻¹
      have he : S.act g⁻¹ (S.act g x) = x := calc
        _ = S.act (g⁻¹ * g) x := by rw [map_mul]; rfl
        _ = x := by rw [inv_mul_cancel, map_one]; rfl
      exact h (he ▸ hh)
    rw [Pi.mul_apply, hz _ hn, zero_mul, mul_zero]
  refine ⟨_, S.average_smooth hsm, (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hts, hts.trans hu, S.transforms_average _, S.average_agrees hφ ?_⟩
  filter_upwards [he, shrinking_unitBump.one s hs] with x hx hb h
  exact (congrArg (· * p x) hb).trans ((one_mul _).trans (hx h))

end Symmetry
end Langlands.Endoscopy.GeometricTransfer.RealCusp.Coordinates.Patch
