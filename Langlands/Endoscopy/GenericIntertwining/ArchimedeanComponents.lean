import Langlands.Endoscopy.GenericIntertwining.ArchimedeanModels

/-! # Smooth functions on the two cosets of an open subgroup -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive
open _root_.Topology

/-- An open subgroup and a complementary involution. The subgroup need not be
connected in its analytic topology. -/
structure Component (H G : Type*) [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] where
  inc : H →* G
  embedding : IsOpenEmbedding inc
  ε : G
  square : ε * ε = 1
  outside : ∀ h, ε ≠ inc h
  cover : ∀ g, (∃ h, g = inc h) ∨ (∃ h, g = ε * inc h)
  τ : H ≃* H
  conj : ∀ h, inc (τ h) = ε * inc h * ε

namespace Component
variable {H G : Type*} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
  (c : Component H G)

@[simp] theorem inv_ε : c.ε⁻¹ = c.ε := inv_eq_of_mul_eq_one_right c.square

@[simp] theorem twist_twice (h : H) : c.τ (c.τ h) = h := by
  apply c.embedding.injective
  rw [c.conj, c.conj, ← mul_assoc, ← mul_assoc, c.square, one_mul, mul_assoc, c.square, mul_one]

theorem mul_ε (h : H) : c.inc h * c.ε = c.ε * c.inc (c.τ h) := by
  rw [c.conj, ← mul_assoc, ← mul_assoc, c.square, one_mul]

/-- The left coset charts allow right derivatives without changing the direction. -/
def chart : Bool → H → G
  | false => c.inc
  | true => fun h => c.ε * c.inc h

theorem exists_chart (g : G) : ∃ b h, c.chart b h = g := by
  rcases c.cover g with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · exact ⟨false,h,rfl⟩
  · exact ⟨true,h,rfl⟩

theorem chart_mul (b : Bool) (x y : H) : c.chart b (x * y) = c.chart b x * c.inc y := by
  cases b <;> simp only [chart, map_mul, mul_assoc]

theorem chart_ε (b : Bool) (x : H) : c.chart b x * c.ε = c.chart (!b) (c.τ x) := by
  cases b
  · exact c.mul_ε x
  · exact (c.conj x).symm

theorem ε_chart (b : Bool) (x : H) : c.ε * c.chart b x = c.chart (!b) x := by
  cases b
  · rfl
  · simp [chart, ← mul_assoc, c.square]

theorem chart_disjoint (x y : H) : c.inc x ≠ c.ε * c.inc y := by
  intro eq
  apply c.outside (x * y⁻¹)
  rw [map_mul, map_inv, eq, mul_inv_cancel_right]

theorem chart_injective {a b : Bool} {x y : H} (h : c.chart a x = c.chart b y) :
    a = b ∧ x = y := by
  cases a <;> cases b
  · exact ⟨rfl, c.embedding.injective h⟩
  · exact (c.chart_disjoint x y h).elim
  · exact (c.chart_disjoint y x h.symm).elim
  · exact ⟨rfl, c.embedding.injective (mul_left_cancel h)⟩

variable {E : Type*}

def glue (f : Bool → H → E) (g : G) : E :=
  f (c.exists_chart g).choose (c.exists_chart g).choose_spec.choose

@[simp] theorem glue_chart (f : Bool → H → E) (b : Bool) (h : H) :
    c.glue f (c.chart b h) = f b h := by
  obtain ⟨ha, hx⟩ := c.chart_injective (c.exists_chart (c.chart b h)).choose_spec.choose_spec
  exact congrArg₂ f ha hx

@[simp] theorem glue_restrict (f : G → E) : c.glue (fun b => f ∘ c.chart b) = f := by
  funext g
  obtain ⟨b,h,rfl⟩ := c.exists_chart g
  exact c.glue_chart _ b h

variable [IsTopologicalGroup G]

theorem continuous_twist : Continuous c.τ := by
  apply c.embedding.isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, c.conj]
  exact (continuous_const.mul c.embedding.continuous).mul continuous_const

theorem chart_embedding (b : Bool) : IsOpenEmbedding (c.chart b) := by
  cases b
  · exact c.embedding
  · exact (Homeomorph.mulLeft c.ε).isOpenEmbedding.comp c.embedding

theorem continuous_iff [TopologicalSpace E] {f : G → E} :
    Continuous f ↔ ∀ b, Continuous (f ∘ c.chart b) := by
  refine ⟨fun h b => h.comp (c.chart_embedding b).continuous, fun h => continuous_iff_continuousAt.mpr ?_⟩
  intro g
  obtain ⟨b,x,rfl⟩ := c.exists_chart g
  exact (c.chart_embedding b).continuousAt_iff.mp (h b).continuousAt

section Smooth
variable {ι : Type*} (γ : ι → Multiplicative ℝ →* H) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev curves (i : ι) : Multiplicative ℝ →* G := c.inc.comp (γ i)

theorem smooth_iff {F : G → E} :
    IsSmoothAlong (c.curves γ) F ↔ ∀ b, IsSmoothAlong γ (F ∘ c.chart b) := by
  constructor
  · rintro ⟨D,hd,hc,hd'⟩ b
    refine ⟨fun w => D w ∘ c.chart b, by simp only [hd],
      fun w => (hc w).comp (c.chart_embedding b).continuous, ?_⟩
    intro i w h
    simpa only [Function.comp_apply, c.chart_mul, curves, MonoidHom.comp_apply] using
      hd' i w (c.chart b h)
  · intro h
    choose D hd hc hd' using h
    refine ⟨fun w => c.glue (fun b => D b w), ?_, ?_, ?_⟩
    · simp only [hd, glue_restrict]
    · intro w
      apply c.continuous_iff.mpr
      intro b
      simpa only [Function.comp_def, glue_chart] using hc b w
    · intro i w g
      obtain ⟨b,x,rfl⟩ := c.exists_chart g
      simp only [curves, MonoidHom.comp_apply, ← c.chart_mul, glue_chart]
      exact hd' b i w x

omit [IsTopologicalGroup G] in
theorem derivative_chart (F : G → E) (w : List ι) (b : Bool) (h : H) :
    iteratedRightDerivative (c.curves γ) w F (c.chart b h) =
      iteratedRightDerivative γ w (F ∘ c.chart b) h := by
  induction w generalizing h with
  | nil => rfl
  | cons i w ih =>
    simp only [iteratedRightDerivative, rightDerivative, curves, MonoidHom.comp_apply,
      ← c.chart_mul, ih]

/-- Joint continuity of the iterated right derivatives of a family. For a locally
compact group this tests continuity into the compact-open smooth topology. -/
def SmoothFamily {X T : Type*} [Group X] [TopologicalSpace X] [TopologicalSpace T]
    (δ : ι → Multiplicative ℝ →* X) (F : T → X → E) : Prop :=
  ∀ w, Continuous (fun p : T × X => iteratedRightDerivative δ w (F p.1) p.2)

theorem family_iff {T : Type*} [TopologicalSpace T] (F : T → G → E) :
    SmoothFamily (c.curves γ) F ↔ ∀ b, SmoothFamily γ (fun t => F t ∘ c.chart b) := by
  have hb (b : Bool) := (IsOpenEmbedding.id (X := T)).prodMap (c.chart_embedding b)
  constructor
  · intro hf b w
    simpa only [Function.comp_def, Prod.map, id_eq, c.derivative_chart] using
      (hf w).comp (hb b).continuous
  · intro hf w
    apply continuous_iff_continuousAt.mpr
    rintro ⟨t,g⟩
    obtain ⟨b,h,rfl⟩ := c.exists_chart g
    refine ((hb b).continuousAt_iff (x := (t,h))).mp ?_
    simpa only [Function.comp_def, Prod.map, id_eq, c.derivative_chart] using
      (hf b w).continuousAt (x := (t,h))

end Smooth
end Component
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
