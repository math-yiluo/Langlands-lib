import Langlands.Global.HermitianFrameAxis
import Langlands.Global.CompactFiltrationHaar

/-! # Preservation of additive measure by the frame norm correction -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

open Langlands.Shimura Set MeasureTheory MeasureTheory.Measure

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] [TopologicalSpace D]
local notation "V" => (D × D × D)

/-- The selected summand of an additive lattice is the first term of a deep
filtration and the idempotent acts as the identity on that term. -/
structure IsFrameFiltrationAt (σ : AlgebraInvolution R D) (a : Dˣ) (c e : R)
    (I : AddSubgroup D) (J : ℕ → AddSubgroup D) : Prop extends IsDeepFrameFiltration σ a c J where
  idem : e*e = e
  le : J 0 ≤ I
  project : ∀ {x}, x ∈ I → e • x ∈ J 0
  fixed : ∀ {x}, x ∈ J 0 → e • x = x

namespace IsFrameFiltrationAt

variable {σ : AlgebraInvolution R D} {a : Dˣ} {c e : R} {I : AddSubgroup D}
    {J : ℕ → AddSubgroup D} (h : IsFrameFiltrationAt σ a c e I J)
include h

theorem cube : IsSeparatedCompactFiltration (fun n => frameCube (J n)) where
  compact n := (h.compact n).prod ((h.compact n).prod (h.compact n))
  step n _ hx := ⟨h.step n hx.1,h.step n hx.2.1,h.step n hx.2.2⟩
  separated x hx := Prod.ext (h.separated x.1 fun n => (hx n).1)
    (Prod.ext (h.separated x.2.1 fun n => (hx n).2.1) (h.separated x.2.2 fun n => (hx n).2.2))

theorem cube_project {x : V} (hx : x ∈ frameCube I) : e • x ∈ frameCube (J 0) :=
  ⟨h.project hx.1,h.project hx.2.1,h.project hx.2.2⟩

theorem cube_fixed {x : V} {n : ℕ} (hx : x ∈ frameCube (J n)) : e • x = x := by
  have hl := antitone_nat_of_succ_le h.step (Nat.zero_le n)
  exact Prod.ext (h.fixed (hl hx.1)) (Prod.ext (h.fixed (hl hx.2.1)) (h.fixed (hl hx.2.2)))

theorem half_pair {n m : ℕ} {x y : V} (hx : x ∈ frameCube (J n)) (hy : y ∈ frameCube (J m)) :
    c • framePair σ (↑a⁻¹ : D) x y ∈ J (n+m+1) := by
  rw [framePair,smul_add,smul_add]
  exact (J _).add_mem (h.weighted (h.stable hx.1) hy.1)
    ((J _).add_mem (h.prod (h.stable hx.2.1) hy.2.2) (h.prod (h.stable hx.2.2) hy.2.1))

variable [IsTopologicalRing D] [ContinuousConstSMul R D]
    (hσ : Continuous σ) (s : FrameAxis)
include hσ

/-- In displacement coordinates the norm correction improves the precision
of differences supported on the selected summand. -/
theorem perturbation : IsFiltrationPerturbation (fun n => frameCube (J n)) (frameCube I)
    (s.correction σ a c e) := by
  have hmem (n : ℕ) (w : D) (hw : w ∈ J n) : s.insert w ∈ frameCube (J n) := by
    cases s
    · exact ⟨hw,(J n).zero_mem,(J n).zero_mem⟩
    · exact ⟨(J n).zero_mem,(J n).zero_mem,hw⟩
  refine ⟨fun _ hx => ⟨h.le hx.1,h.le hx.2.1,h.le hx.2.2⟩,?_,?_,?_⟩
  · cases s <;> unfold FrameAxis.correction FrameAxis.insert framePair <;> dsimp <;> fun_prop
  · intro x hx
    exact hmem 0 _ (h.step 0 (h.half_pair (h.cube_project hx) (h.cube_project hx)))
  · intro n x hx y hy hd
    have hxy : e • x - e • y ∈ frameCube (J n) := by rw [← smul_sub,h.cube_fixed hd]; exact hd
    have h₁ := h.half_pair hxy (h.cube_project hx)
    have h₂ := h.half_pair (h.cube_project hy) hxy
    rw [Nat.zero_add] at h₂
    have he (u v : D) : s.insert u - s.insert v = s.insert (u-v) := by
      cases s <;> ext <;> simp [FrameAxis.insert]
    rw [FrameAxis.correction,FrameAxis.correction,he]
    apply hmem
    have ha := (J (n+1)).add_mem h₁ h₂
    rwa [framePair_sub_left,framePair_sub_right,smul_sub,smul_sub,sub_add_sub_cancel] at ha

variable [T2Space D] [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]

/-- The corrected coordinates are a measure preserving bijection of the cube. -/
theorem changeOfVariables (μ : Measure V) [μ.IsAddHaarMeasure] (hc : IsCompact (I : Set D)) :
    BijOn (fun x => x + s.correction σ a c e x) (frameCube I) (frameCube I) ∧
    MeasurePreserving (fun x => x + s.correction σ a c e x)
      (μ.restrict (frameCube I)) (μ.restrict (frameCube I)) := by
  have hp := h.perturbation hσ s
  exact ⟨hp.bijOn h.cube,hp.measurePreserving h.cube μ (hc.prod (hc.prod hc))⟩

end IsFrameFiltrationAt
end Langlands.Global.WeilSiegel
