import Langlands.Endoscopy.GeometricTransfer.ChamberBump
import Langlands.Endoscopy.GeometricTransfer.ChamberElliptic

/-! # Compactly supported equivariant lifts of elliptic Taylor polynomials -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Chamber.EllipticPiece
open RayJet
universe u v w
attribute [local instance] group finite
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  (B : EllipticPiece charts) [FiniteDimensional ℝ B.base.E]

/-- An invariant smooth bump supported inside the prescribed neighborhood.
The group action need not preserve the chosen norm. -/
theorem invariantBump {U : Set B.base.E} (hU : U ∈ 𝓝 0) :
    ∃ b : B.base.E → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧
      (∀ᶠ x in 𝓝 0, b x = 1) ∧ ∀ (g : B.W) x, b (B.act g x) = b x := by
  classical
  let _ := Fintype.ofFinite B.W
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let f := dilate (unitBump B.base.E) r
  let b : B.base.E → ℂ := fun x => ∏ g : B.W, f (B.act g x)
  have hs : tsupport b ⊆ Metric.closedBall 0 r := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    apply hx
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : B.W))
    rw [map_one]
    exact shrinking_unitBump.off r hr x h
  refine ⟨b, ?_, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hsub, ?_, ?_⟩
  · exact contDiff_prod (f := fun g x => f (B.act g x)) fun g _ =>
      (shrinking_unitBump.smooth _ hr).comp (B.act g).toContinuousLinearMap.contDiff
  · have h : ∀ᶠ x in 𝓝 (0 : B.base.E), ∀ g, f (B.act g x) = 1 := by
      apply eventually_all.mpr
      intro g
      have ht := (B.act g).continuous.tendsto 0
      rw [map_zero] at ht
      exact ht.eventually (shrinking_unitBump.one _ hr)
    exact h.mono fun _ hx => Finset.prod_eq_one fun g _ => hx g
  · intro g x
    apply Fintype.prod_equiv (Equiv.mulRight g)
    intro h
    change f (B.act h (B.act g x)) = f (B.act (h * g) x)
    rw [map_mul]
    rfl

/-- Any smooth function with the required character has an equivariant compact
representative of its germ within the specified neighborhood. -/
theorem compactGerm {U : Set B.base.E} (hU : U ∈ 𝓝 0) {p : B.base.E → ℂ}
    (hp : ContDiff ℝ ∞ p) (ht : B.Transforms p) :
    ∃ f : B.base.E → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      B.Transforms f ∧ f =ᶠ[𝓝 0] p := by
  obtain ⟨b, hb, hc, hs, ho, hi⟩ := B.invariantBump hU
  refine ⟨b * p, hb.mul hp, hc.mul_right, (tsupport_mul_subset_left).trans hs, ?_, ?_⟩
  · intro g v
    rw [Pi.mul_apply, Pi.mul_apply, hi, ht, mul_left_comm]
  · filter_upwards [ho] with v hv
    rw [Pi.mul_apply, hv, one_mul]

/-- Local cuspidal image condition for smooth functions supported in one patch. -/
def SmoothLifts (C : Submodule ℂ A.Q) : Prop :=
  ∃ U ∈ 𝓝 (0 : B.base.E), ∀ f : B.base.E → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ U → B.Transforms f → ∃ y ∈ C, ∀ d z, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      A.tests.eval ((charts d).point z t) y = B.weight d z * f (t • B.coord d z)

variable {B}

theorem SmoothLifts.polynomial {C : Submodule ℂ A.Q} (h : B.SmoothLifts C) :
    B.PolynomialLifts C := by
  obtain ⟨U, hU, lift⟩ := h
  intro n L hL
  let p : B.base.E → ℂ := fun v => L (fun _ => v)
  have hp : ContDiff ℝ ∞ p := L.contDiff.comp (ContinuousLinearMap.pi fun _ : Fin n =>
    ContinuousLinearMap.id ℝ B.base.E).contDiff
  obtain ⟨f, hf, hc, hs, ht, he⟩ := B.compactGerm hU hp hL
  obtain ⟨y, hy, hmatch⟩ := lift f hf hc hs ht
  refine ⟨y, hy, fun d z => ?_⟩
  let v := B.coord d z
  have hv : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have hd : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    simpa using (hd.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [hmatch d z, hv.eventually he] with t h₁ h₂
  change f (t • B.coord d z) = L (fun _ => t • B.coord d z) at h₂
  rw [h₁, h₂, L.map_smul_univ (fun _ => t) (fun _ => B.coord d z)]
  simp [mul_left_comm]

end Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Chamber.EllipticPiece
