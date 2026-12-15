import Langlands.Global.HermitianUnitaryPivot
import Langlands.Global.HermitianFrameShear
import Langlands.Global.HermitianCompactFrame

/-! # Coordinates on the stabilizer of a hyperbolic vector -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000
open Langlands.Shimura Module Set

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D) (a : D)
local notation "V" => (D × D × D)
local notation "U" => frameUnitary σ a

/-- The line multiplier and the two entries of the third column in the
stabilizer of the middle vector. -/
structure IsFrameLineData (g : U) (u : Dˣ) (p q : D) : Prop where
  fixed : g.val (0,1,0) = (0,1,0)
  line : σ u.val * a * u.val = a
  null : σ p * a * p + (q + σ q) = 0
  first : g.val (1,0,0) = (u.val,-(σ p * a * u.val),0)
  last : g.val (0,0,1) = (p,q,1)

theorem frameUnitary_columns (ha : IsUnit a) (g : U) (x : V) :
    g.val x = frameRight x.1 (g.val (1,0,0)) +
      (frameRight x.2.1 (g.val (0,1,0)) + frameRight x.2.2 (g.val (0,0,1))) := by
  rw [← frameUnitary_right σ a ha,← frameUnitary_right σ a ha,← frameUnitary_right σ a ha,
    ← map_add,← map_add]
  congr 1; ext <;> simp [frameRight]

private theorem frame_last_coordinate {g : U} (hg : g.val (0,1,0) = (0,1,0)) (v : V) :
    (g.val v).2.2 = v.2.2 := by
  have h := g.property (0,1,0) v
  rw [hg] at h
  simpa [framePair] using h

private theorem first_mul {g : U} (ha : IsUnit a) (hg : g.val (0,1,0) = (0,1,0)) :
    (g.val (1,0,0)).1 * (g.val.symm (1,0,0)).1 = 1 := by
  have hi : g.val.symm (0,1,0) = (0,1,0) := g.val.symm_apply_eq.mpr hg.symm
  have hz := frame_last_coordinate σ a (g := g⁻¹) hi (1,0,0)
  change (g.val.symm (1,0,0)).2.2 = 0 at hz
  have he := congrArg Prod.fst (frameUnitary_columns σ a ha g (g.val.symm (1,0,0)))
  simpa [frameRight,hg,hz] using he.symm

theorem exists_frameLineData (ha : IsUnit a) (g : U) (hg : g.val (0,1,0) = (0,1,0)) :
    ∃ (u : Dˣ) (p q : D), IsFrameLineData σ a g u p q := by
  let u : Dˣ := ⟨(g.val (1,0,0)).1,(g.val.symm (1,0,0)).1,first_mul σ a ha hg,
    first_mul σ a (g := g⁻¹) ha (g.val.symm_apply_eq.mpr hg.symm)⟩
  have h₁ : (g.val (1,0,0)).2.2 = 0 := frame_last_coordinate σ a hg _
  have h₃ : (g.val (0,0,1)).2.2 = 1 := frame_last_coordinate σ a hg _
  refine ⟨u,(g.val (0,0,1)).1,(g.val (0,0,1)).2.1,hg,?_,?_,?_,?_⟩
  · simpa [framePair,h₁] using g.property (1,0,0) (1,0,0)
  · have he := g.property (0,0,1) (0,0,1)
    simp [framePair,h₃] at he
    simpa [add_comm (σ _)] using he
  · refine Prod.ext rfl (Prod.ext ?_ h₁)
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    simpa [framePair,h₁,h₃] using g.property (0,0,1) (1,0,0)
  · exact Prod.ext rfl (Prod.ext rfl h₃)

/-- Left multiplication on the Hermitian line. -/
def lineMultiplication (R : Type) [CommRing R] [Algebra R D] (u : Dˣ) : D ≃ₗ[R] D where
  toFun x := u.val * x
  invFun x := (↑u⁻¹ : D) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' := mul_add _
  map_smul' r x := mul_smul_comm _ _ _

/-- Extend a line isometry by the identity on the hyperbolic plane. -/
def frameLineIsometry (u : Dˣ) (hu : σ u.val * a * u.val = a) : U :=
  ⟨(lineMultiplication R u).prodCongr (LinearEquiv.refl R (D × D)),by
    intro x y
    change framePair σ a (u.val * x.1,x.2) (u.val * y.1,y.2) = _
    simp only [framePair,σ.apply_mul]
    rw [mul_assoc (σ x.1),mul_assoc (σ x.1),← mul_assoc _ u.val,hu,← mul_assoc]⟩

/-- A triangular isometry fixing the middle vector. -/
def frameRadical (hs : σ a = a) (p q : D) (hq : σ p * a * p + (q + σ q) = 0) : U :=
  frameInterchange σ a * ⟨framePivot σ a p 1 q,framePivot_pair σ a p 1 q hs hq⟩ *
    frameInterchange σ a

theorem frameRadical_apply (hs : σ a = a) (p q : D) (hq : σ p * a * p + (q + σ q) = 0)
    (x y z : D) : (frameRadical σ a hs p q hq).val (x,y,z) =
      (x + p*z,y + q*z - σ p*a*x,z) := by
  change (x + p*z, (framePivot σ a p 1 q (x,z,y)).2.2, (framePivot σ a p 1 q (x,z,y)).2.1) = _
  simp [framePivot]

theorem IsFrameLineData.apply {g : U} {u : Dˣ} {p q : D} (h : IsFrameLineData σ a g u p q)
    (ha : IsUnit a) (x y z : D) : g.val (x,y,z) =
      (u.val*x + p*z,y + q*z - σ p*a*u.val*x,z) := by
  rw [frameUnitary_columns σ a ha,h.first,h.fixed,h.last]
  ext <;> simp [frameRight]
  abel

variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    [Module.Finite R D] [Module.Free R D] [TopologicalSpace D] [IsTopologicalRing D]
    [IsModuleTopology R D]

/-- Compact bounds on the three free entries give a compact bound on
isometries fixing the middle vector. -/
theorem compact_frameLine (ha : IsUnit a) {C P Q : Set D} (hc : IsCompact C)
    (hp : IsCompact P) (hq : IsCompact Q) : ∃ K : Set U, IsCompact K ∧ ∀ g : U,
    g.val (0,1,0) = (0,1,0) → (g.val (1,0,0)).1 ∈ C →
    (g.val (0,0,1)).1 ∈ P → (g.val (0,0,1)).2.1 ∈ Q → g ∈ K := by
  let S : Set U := {g | g.val (0,1,0) = (0,1,0) ∧ (g.val (1,0,0)).1 ∈ C ∧
    (g.val (0,0,1)).1 ∈ P ∧ (g.val (0,0,1)).2.1 ∈ Q}
  suffices ∃ K : Set U, IsCompact K ∧ S ⊆ K by
    obtain ⟨K,hK,h⟩ := this
    exact ⟨K,hK,fun _ h₀ h₁ h₂ h₃ => h ⟨h₀,h₁,h₂,h₃⟩⟩
  apply exists_compact_frameUnitary σ a ha
  rintro ⟨x,y,z⟩
  let F := fun t : V => (t.1*x + t.2.1*z,y + t.2.2*z - σ t.2.1*a*t.1*x,z)
  have hs : Continuous σ.linear := IsModuleTopology.continuous_of_linearMap σ.linear
  have hf : Continuous F := by unfold F; fun_prop
  refine ⟨_,(hc.prod (hp.prod hq)).image hf,?_⟩
  rintro g ⟨h₀,h₁,h₂,h₃⟩
  obtain ⟨u,p,q,h⟩ := exists_frameLineData σ a ha g h₀
  rw [h.first] at h₁
  rw [h.last] at h₂ h₃
  exact ⟨(u.val,p,q),⟨h₁,h₂,h₃⟩,(h.apply σ a ha x y z).symm⟩

end Langlands.Global.WeilSiegel
