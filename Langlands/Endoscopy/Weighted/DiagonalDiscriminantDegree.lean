import Langlands.Endoscopy.Weighted.DiagonalLowerDiscriminant
import Langlands.Endoscopy.Weighted.DiagonalOtherBase
import Langlands.Endoscopy.Weighted.ReciprocalNorm

/-! # Degree of the discriminant divisor on the diagonal quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo InvariantCoordinates MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 15000
universe u v

namespace DiagonalPencil
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n)

/-- Weighted substitution multiplies the degree of a section by the polynomial weight. -/
theorem glues_aeval {ι : Type*} {m d : ℕ} {w : ι → ℕ} {x : ι → P.Pair}
    {f : MvPolynomial ι k} (hf : IsWeightedHomogeneous w f d)
    (hx : ∀ i, x i ∈ P.sections (m * w i)) :
    P.Glues (by decide : true ≠ false) (m * d) (aeval (fun i => (x i).1) f)
      (aeval (fun i => (x i).2) f) := by
  let t := P.restrictPatch false (P.parameter false)
  let z := fun i => P.transition (by decide : true ≠ false) (P.restrictPatch true (x i).1)
  have h (i : ι) : P.restrictPatch false (x i).2 = z i * t ^ (m * w i) := hx i
  rw [Glues, comp_aeval_apply, comp_aeval_apply]
  change aeval (fun i => P.restrictPatch false (x i).2) f = _
  rw [← AlgEquiv.coe_toAlgHom, comp_aeval_apply]
  change _ = aeval z f * t ^ (m * d)
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add f g _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_mul]
  | monomial a c ha =>
    rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
    simp_rw [h, mul_pow, ← pow_mul]
    rw [Finset.prod_mul_distrib, mul_assoc, Finset.prod_pow_eq_pow_sum, ← ha,
      Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    simp only [smul_eq_mul, mul_assoc, Nat.mul_comm]

/-- The degree of the projection to the parameter line, measured on the quotient. -/
def projectionDegree : ℕ := Module.finrank k
  (P.deckFixed true ⧸ Ideal.span {P.fixedParameter true})

theorem fixedProject_X (s : Bool) : P.fixedProject s Polynomial.X = P.fixedParameter s :=
  Polynomial.aeval_X _

theorem coprime_of_unit_on_fibre {s : Bool} {y : P.deckFixed s}
    (hy : ∀ q ∈ P.zeroFibre s, y ∉ q) : IsCoprime y (P.fixedParameter s) := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hn
  obtain ⟨q, hq, h⟩ := Ideal.exists_le_maximal _ hn
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem] at h
  exact hy q ⟨hq, h.2⟩ h.1

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
variable [NeZero n]

theorem colength_fixed {m : ℕ} {x : P.deckFixed true} {y : P.deckFixed false}
    (hg : P.Glues (by decide : true ≠ false) m x.val y.val) (hx : x ≠ 0)
    (hy : ∀ q ∈ P.zeroFibre false, y ∉ q) :
    Module.finrank k (P.deckFixed true ⧸ Ideal.span {x}) = m * P.projectionDegree := by
  let F := FractionRing (P.deckFixed false)
  let E := FractionRing (P.rationalPatch false)
  have h : true ≠ false := by decide
  let := (P.otherBase h F E).toAlgebra
  have := P.otherBase_fraction h F E
  rw [projectionDegree, ← P.fixedProject_X true]
  apply ReciprocalNorm.colength F (P.fixedProject true) (P.fixedProject false)
    (P.injective_fixedProject true) (P.injective_fixedProject false)
    (P.finite_fixedProject true) (P.finite_fixedProject false) _ _ hx
    (by rw [P.fixedProject_X]; exact P.coprime_of_unit_on_fibre hy)
  · rw [P.fixedProject_X]
    exact P.otherBase_eq_of_glues h F E hg
  · intro z
    rw [show Polynomial.C z = algebraMap k (Polynomial k) z from rfl, AlgHom.commutes, AlgHom.commutes]
    exact P.otherBase_constant h F E z
  · rw [P.fixedProject_X, P.fixedProject_X, mul_comm]
    exact P.otherBase_parameter h F E

end DiagonalPencil

namespace RootInduction.DiagonalModel
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {E : RootInduction ρ σ S M}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {r : ℕ} [NeZero r] {B : E.DiagonalModel π r}
    {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (hx : J.Sections m x)

theorem lowerDiscriminant_glues :
    B.twist.P.Glues (by decide : true ≠ false) (m * Nat.card D.I)
      (B.lowerDiscriminant true hx).val (B.lowerDiscriminant false hx).val :=
  B.twist.P.glues_aeval (x := x) (E.endoscopicChart.ambientDiscriminant_weight B.data.T) hx.section_mem

theorem lowerDiscriminant_colength (hb : B.lowerDiscriminant true hx ≠ 0) :
    Module.finrank B.k (B.twist.P.deckFixed true ⧸ Ideal.span {B.lowerDiscriminant true hx}) =
      m * B.twist.P.projectionDegree * Nat.card D.I := by
  rw [mul_right_comm]
  exact B.twist.P.colength_fixed (y := B.lowerDiscriminant false hx) (lowerDiscriminant_glues hx)
    hb (fun _ hq => lowerDiscriminant_unit_on_fibre hx hq (.inr rfl))

end RootInduction.DiagonalModel
end Langlands.Endoscopy.Weighted
