import Langlands.Representation.RealReductive.VoganLieLevi
import Langlands.Algebra.HarishChandra.CartanThroughElement
import Langlands.Algebra.HarishChandra.RealWeightCenterProjection
import Langlands.Algebra.HarishChandra.MirrorVermaCharacter

/-! # A real grading constraint on nonvanishing covariants -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v i
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} (hC : IsSplitCartan H) (B : WeightBasis H) (X : H)

/-- The element defines a real adjoint grading in this weight basis. -/
def RealGrading (B : WeightBasis H) (X : H) : Prop := ∀ a, (B.w a X).im = 0

variable {B X} (h : RealGrading B X)
include h

theorem RealGrading.eigen (a : Fin B.n) :
    ⁅(X : L),B.b a⁆ = ((B.w a X).re : ℂ) • B.b a := by
  rw [show ((B.w a X).re : ℂ) = B.w a X from Complex.ext rfl (h a).symm]
  exact (mem_weightSpace _ _).mp (B.mem a) X

theorem RealGrading.neg : RealGrading B (-X) := by
  intro a
  rw [map_neg,Complex.neg_im,h a,neg_zero]

variable [FiniteDimensional ℂ L]
include hC in
/-- Extend the signs at a possibly singular grading element, without changing
the value of the positive half-sum on the element itself. -/
theorem RealGrading.exists_regular :
    ∃ Y : H, IsRealRegular H Y ∧ (∀ a, 0 < (B.w a X).re → 0 < (B.w a Y).re) ∧
      B.rho Y X = B.rho X X := by
  classical
  obtain ⟨Y,hy,hd⟩ := exists_isRealRegular_dominant hC X
  have hyx (a : Fin B.n) := hd _ (B.weightSpace_ne_bot a)
  have hxy (a : Fin B.n) (ha : 0 < (B.w a X).re) : 0 < (B.w a Y).re := by
    have ha' := B.ne_zero_of_re_ne_zero ha.ne'
    rcases lt_or_gt_of_ne ((B.isRealRegular_iff Y).mp hy a ha') with hn|hp
    · obtain ⟨b,hb⟩ := B.exists_neg hC a ha'
      have hh := hyx b
      rw [hb,LinearMap.neg_apply,LinearMap.neg_apply,Complex.neg_re,Complex.neg_re] at hh
      exact False.elim (ha.not_ge (neg_nonneg.mp (hh (neg_pos.mpr hn))))
    · exact hp
  refine ⟨Y,hy,hxy,?_⟩
  rw [WeightBasis.rho,WeightBasis.rho,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,LinearMap.sum_apply]
  congr 1
  symm
  refine Finset.sum_subset (fun a ha => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hxy a (Finset.mem_filter.mp ha).2⟩) ?_
  intro a ha hax
  have hn : ¬ 0 < (B.w a X).re := fun hpos => hax (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpos⟩)
  exact Complex.ext (le_antisymm (not_lt.mp hn) (hyx a (Finset.mem_filter.mp ha).2)) (h a)

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {I : Type i} (C : VoganLieResolution π I)
  {A : LieSubalgebra ℂ L} {χ : Module.Dual ℂ L}
  (ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ)
  (hs : ∀ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) (v : V),
    lift ℂ π z.val v = ψ z • v)
include hC hs

/-- If the covariance conditions contain the grading element and kill all
positive eigenspaces, nonvanishing determines a shifted parameter value. -/
theorem parameter_of_positive (hx : (X : L) ∈ A)
    (hn : ∀ (x : L) (r : ℝ), 0 < r → ⁅(X : L),x⁆ = (r : ℂ) • x → x ∈ A ∧ χ x = 0)
    (hc : ¬ C.Acyclic A χ) :
    ∃ Λ : Module.Dual ℂ H, IsHarishChandraParameter H Λ ψ ∧ Λ X + B.rho X X = χ X := by
  classical
  let M := lieCentralizerOf ℂ (X : L)
  let j := M.incl
  have hi : Function.Injective j := fun _ _ he => Subtype.ext he
  have hr : LinearMap.range j.toLinearMap = LinearMap.ker (LieAlgebra.ad ℂ L (X : L)) := by
    ext x
    rw [LinearMap.mem_ker,LieAlgebra.ad_apply]
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun he => ⟨⟨x,he⟩,rfl⟩⟩
  obtain ⟨p,hp⟩ := exists_centerProjection_of_real_weights B.b (fun a => (B.w a X).re)
    (X : L) h.eigen j hi hr
  let N := Submodule.span ℂ (B.b '' {a | 0 < (B.w a X).re})
  have hN : N ≤ A.toSubmodule ⊓ LinearMap.ker χ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact hn _ _ ha (h.eigen a)
  obtain ⟨Y,hy,hpos,hρ⟩ := h.exists_regular hC
  have hNY : N ≤ positiveRootSubmodule H Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact mem_positiveRootSubmodule (hpos a ha) (B.mem a)
  rw [← hρ]
  exact C.parameter_of_levi hC X hi hr hy B ψ hs hx (fun _ h => hN h) hNY
    (fun z => ⟨p z,hp z⟩) hc

/-- For the opposite nilradical, the grading value of the parameter is the
covariance value plus the half-sum of the positive roots evaluated there. -/
theorem parameter_of_negative (hx : (X : L) ∈ A)
    (hn : ∀ (x : L) (r : ℝ), r < 0 → ⁅(X : L),x⁆ = (r : ℂ) • x → x ∈ A ∧ χ x = 0)
    (hc : ¬ C.Acyclic A χ) :
    ∃ Λ : Module.Dual ℂ H, IsHarishChandraParameter H Λ ψ ∧ Λ X = χ X + B.rho X X := by
  have hneg (x : L) (r : ℝ) (hr : 0 < r) (he : ⁅((-X : H) : L),x⁆ = (r : ℂ) • x) :
      x ∈ A ∧ χ x = 0 := by
    apply hn x (-r) (neg_neg_of_pos hr)
    change ⁅-(X : L),x⁆ = _ at he
    rw [neg_lie] at he
    rw [Complex.ofReal_neg,neg_smul,← he,neg_neg]
  obtain ⟨Λ,hΛ,he⟩ := C.parameter_of_positive hC h.neg ψ hs (A.neg_mem hx) hneg hc
  refine ⟨Λ,hΛ,?_⟩
  change Λ (-X) + B.rho (-X) (-X) = χ (-(X : L)) at he
  rw [B.rho_neg hC,map_neg,map_neg,map_neg,LinearMap.neg_apply,neg_neg] at he
  linear_combination -he

end Langlands.RealReductive.VoganLieResolution
