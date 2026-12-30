import Langlands.Endoscopy.Weighted.FacetOriginParameterCriterion

/-! # Restricting tame parameters to a smooth closed subscheme -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open IsLocalRing LocalGalois LocalGalois.Separable

universe r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

variable {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} (B : TameFrame A)

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F

variable {X : Type u} [MulAction Gal(SeparableClosure F/F) X]
    {D : Type u} [CommRing D] [Algebra (sepClosureIntegers F) D]
    (q : (D →ₐ[sepClosureIntegers F] sepClosureIntegers F) → X)

/-- The regular functions with tame realizations detect integral tangent vectors
modulo the maximal ideal at the section `x`. -/
def TameTangentTest (x : D →ₐ[O] O) : Prop :=
  ∀ t : D →ₐ[O] DualNumber O, (∀ a, (t a).fst = x a) →
    (∀ a, HasTameRealization B q a → (t a).snd ∈ maximalIdeal O) →
      ∀ a, (t a).snd ∈ maximalIdeal O

variable {B q} {E : Type u} [CommRing E] [Algebra (sepClosureIntegers F) E]

/-- Tame realizations restrict along a map of affine schemes. -/
theorem HasTameRealization.restrict {a : D} (h : HasTameRealization B q a)
    (π : D →ₐ[O] E) :
    HasTameRealization B (fun y : E →ₐ[O] O => q (y.comp π)) (π a) := by
  obtain ⟨g, H, ho, ht, he, hy, hσ⟩ := h
  refine ⟨g, H, ho, ht, he, fun y => hy (y.comp π), fun σ => ?_⟩
  obtain ⟨b, hb⟩ := hσ σ
  exact ⟨π b, fun y => hb (y.comp π)⟩

/-- The tangent test descends to a closed subscheme. -/
theorem TameTangentTest.restrict (π : D →ₐ[O] E) (hπ : Function.Surjective π)
    (x : E →ₐ[O] O) (h : TameTangentTest B q (x.comp π)) :
    TameTangentTest B (fun y : E →ₐ[O] O => q (y.comp π)) x := by
  intro t ht ha b
  obtain ⟨a, rfl⟩ := hπ b
  exact h (t.comp π) (fun c => ht (π c)) (fun c hc => ha (π c) (hc.restrict π)) a

/-- A smooth closed condition on integral sections cuts out a fibre with
tame parameters whenever the ambient test holds at a section of that fibre. -/
theorem TameTangentTest.of_smooth_condition {x : D →ₐ[O] O} (h : TameTangentTest B q x)
    (hselect : CommutativeAlgebra.HenselianParametersStatement.{u})
    (P : (D →ₐ[O] O) → Prop) (hx : P x)
    (hs : ∃ J : Ideal D, Algebra.Smooth O (D ⧸ J) ∧
      ∀ y : D →ₐ[O] O, P y ↔ J ≤ RingHom.ker y.toRingHom) :
    Nonempty (TameParameters B (q '' {y | P y ∧ ∀ a, y a - x a ∈ maximalIdeal O})) := by
  obtain ⟨J, hJ, hP⟩ := hs
  let π := Ideal.Quotient.mkₐ O J
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  let x' := Ideal.Quotient.liftₐ J x ((hP x).mp hx)
  have ex : x'.comp π = x := Ideal.Quotient.liftₐ_comp _ _ _
  have ht := TameTangentTest.restrict (B := B) (q := q) π hπ x' (ex.symm ▸ h)
  have hf := of_regular_coordinates B (fun y : D ⧸ J →ₐ[O] O => q (y.comp π)) hselect x' ht
  suffices he : (fun y : D ⧸ J →ₐ[O] O => q (y.comp π)) ''
      {y | ∀ a, y a - x' a ∈ maximalIdeal O} =
      q '' {y | P y ∧ ∀ a, y a - x a ∈ maximalIdeal O} by rwa [he] at hf
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.comp π, ⟨(hP _).mpr ?_, fun a => ?_⟩, rfl⟩
    · intro a ha
      change y (π a) = 0
      rw [show π a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    · rw [← ex]
      exact hy (π a)
  · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
    let y' := Ideal.Quotient.liftₐ J y ((hP y).mp hy)
    have ey : y'.comp π = y := Ideal.Quotient.liftₐ_comp _ _ _
    refine ⟨y', fun a => ?_, congrArg q ey⟩
    obtain ⟨b, rfl⟩ := hπ a
    change (y'.comp π) b - (x'.comp π) b ∈ maximalIdeal O
    rw [ey, ex]
    exact hy' b

end Langlands.Endoscopy.Weighted.Facet.OriginFibre
