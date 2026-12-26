import Langlands.Endoscopy.Weighted.DiagonalSimpleIdeal
import Langlands.Endoscopy.Weighted.DiagonalTransverseModel
import Langlands.Endoscopy.Weighted.DiagonalPlace

/-! # Valuations of transverse sections -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo MvPolynomial InvariantCoordinates LocalField

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000

namespace DiagonalPencil

section
variable {A : Type*} [CommRing A] (v : AddValuation A (WithTop ℝ)) (hv : ∀ a, 0 ≤ v a)

/-- The centre of a nonnegative valuation on an affine ring. -/
def centre : Ideal A where
  carrier := {a | 0 < v a}
  zero_mem' := by change 0 < v 0; simp [v.map_zero]
  add_mem' := fun {a b} ha hb => lt_of_lt_of_le (lt_min ha hb) (v.map_add a b)
  smul_mem' := fun a b hb => by
    change 0 < v (a*b)
    rw [v.map_mul]
    exact lt_of_lt_of_le hb (le_add_of_nonneg_left (hv a))

theorem centre_isPrime : (centre v hv).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro h
    have hm : 0 < v 1 := show (1 : A) ∈ centre v hv by rw [h]; trivial
    rw [v.map_one] at hm
    exact lt_irrefl _ hm
  · intro a b hab
    change 0 < v (a*b) at hab
    change 0 < v a ∨ 0 < v b
    rw [v.map_mul] at hab
    exact lt_or_ge 0 (v a) |>.imp_right fun h =>
      lt_of_lt_of_le hab (by simpa only [zero_add] using add_le_add_left h (v b))

variable [IsDedekindDomain A]

theorem centre_isMaximal (hu : ∃ y, v y = 1) : (centre v hv).IsMaximal := by
  obtain ⟨y, hy⟩ := hu
  apply (centre_isPrime v hv).isMaximal
  intro h
  have hy' : y ∈ centre v hv := show 0 < v y by rw [hy]; exact zero_lt_one
  rw [h, Ideal.mem_bot] at hy'
  rw [hy', v.map_zero] at hy
  simp at hy

/-- A function outside the square has value at most one if a function of
value one exists in the ring. -/
theorem valuation_le_one_of_notMem_sq (hu : ∃ y, v y = 1) {a : A}
    (ha : a ∉ (centre v hv)^2) : v a ≤ 1 := by
  by_cases h : 0 < v a
  · obtain ⟨J, he⟩ := Ideal.dvd_iff_le.mpr
      (show Ideal.span {a} ≤ centre v hv from (Ideal.span_singleton_le_iff_mem _).mpr h)
    have hJ : ¬ J ≤ centre v hv := by
      intro hj
      apply ha
      rw [sq, ← Ideal.span_singleton_le_iff_mem, he]
      exact mul_le_mul_right hj _
    obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp hJ
    obtain ⟨y, hy⟩ := hu
    have hy' : y ∈ centre v hv := show 0 < v y by rw [hy]; exact zero_lt_one
    have hyb : y * b ∈ Ideal.span {a} := he.symm ▸ Ideal.mul_mem_mul hy' hb
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hyb
    have heq := congrArg v hd
    rw [v.map_mul, v.map_mul, hy, le_antisymm (not_lt.mp (show ¬ 0 < v b from hb')) (hv b),
      add_zero] at heq
    exact (le_add_of_nonneg_right (hv d)).trans_eq heq.symm
  · exact (not_lt.mp h).trans zero_le_one

end

universe u v
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] {P : DiagonalPencil k K n} {s : Bool}

theorem SimpleAway.valuation_le_one {a : P.rationalPatch s} (hs : P.SimpleAway s a)
    (v : AddValuation (P.rationalPatch s) (WithTop ℝ)) (hv : ∀ b, 0 ≤ v b)
    (ht : v (P.parameter s) = 0) (hu : ∃ y, v y = 1) : v a ≤ 1 := by
  have := centre_isMaximal v hv hu
  apply valuation_le_one_of_notMem_sq v hv hu
  apply hs (centre v hv)
  change ¬ 0 < v (P.parameter s)
  rw [ht]; exact lt_irrefl _

end DiagonalPencil

namespace RootInduction.DiagonalModel
universe u v
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {E : RootInduction ρ σ S M}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {r : ℕ} [NeZero r] {B : E.DiagonalModel π r}
    {R : TameResultant B.k D.datum E.endoscopicDatum}
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair}

theorem Transverse.valuation_le_one (hs : Transverse.{u,v,u} B R x)
    {L : Type*} [Field L] [Algebra B.k L] (j : B.twist.P.rationalPatch true →ₐ[B.k] L)
    (v : AddValuation L (WithTop ℝ)) (hv : ∀ b, 0 ≤ v (j b))
    (ht : v (j (B.twist.P.parameter true)) = 0) (hu : ∃ y, v (j y) = 1) :
    v (aeval (fun i => j (B.twist.P.sectionComponent true (x i)))
      (E.reducedDiscriminant B.data.T R)) ≤ 1 := by
  rw [← comp_aeval_apply (fun i => B.twist.P.sectionComponent true (x i)) j]
  exact (DiagonalPencil.SimpleSections.simpleAway hs).valuation_le_one (v.comap j.toRingHom) hv ht hu

end RootInduction.DiagonalModel
end Langlands.Endoscopy.Weighted
