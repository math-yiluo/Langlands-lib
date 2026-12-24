import Langlands.Endoscopy.Weighted.DiagonalResultant
import Langlands.Endoscopy.Weighted.IntegralRootOrders
import Langlands.Endoscopy.Weighted.PairedChamber

/-! # Local root orders at a simple intersection with the reduced discriminant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo InvariantCoordinates MvPolynomial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000

universe u
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}

local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- The three orders are taken over the endoscopic roots, the Levi roots
and the roots outside the Levi, respectively. -/
structure ToralPoint.ProductOrders (Z : ToralPoint D Ω) (S M : Set D.I) (a b c : ℕ) : Prop where
  endoscopic : ν (Z.productOn S) = ((a : ℝ) : WithTop ℝ)
  levi : ν (Z.productOn M) = ((b : ℝ) : WithTop ℝ)
  compl : ν (Z.productOn Mᶜ) = ((c : ℝ) : WithTop ℝ)

variable {F} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {Z : ToralPoint D (SeparableClosure F)}

theorem ToralPoint.IntegralRootOrders.cases_of_bound (hS : Z.IntegralRootOrders F S)
    (hM : Z.IntegralRootOrders F M)
    (h : ν Z.rootProduct + ν (Z.productOn S) ≤ ((2 : ℝ) : WithTop ℝ)) :
    Z.ProductOrders F S M 0 0 0 ∨ Z.ProductOrders F S M 1 1 0 ∨
    Z.ProductOrders F S M 0 2 0 ∨ Z.ProductOrders F S M 0 0 2 := by
  obtain ⟨a, c, ha, hc⟩ := hS
  obtain ⟨b, d, hb, hd⟩ := hM
  have he := congrArg ν ((Z.productOn_mul_compl S).trans (Z.productOn_mul_compl M).symm)
  rw [AddValuation.map_mul, AddValuation.map_mul, ha, hc, hb, hd,
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe] at he
  rw [← Z.productOn_mul_compl S, AddValuation.map_mul, ha, hc,
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at h
  have he' : a + 2 * c = b + 2 * d := by exact_mod_cast he
  have h' : a + 2 * c + a ≤ 2 := by exact_mod_cast h
  have hcases : (a = 0 ∧ b = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 1 ∧ d = 0) ∨
      (a = 0 ∧ b = 2 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ d = 1) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨ha, hb, by simpa using hd⟩
  · exact .inr (.inl ⟨ha, hb, by simpa using hd⟩)
  · exact .inr (.inr (.inl ⟨ha, hb, by simpa using hd⟩))
  · exact .inr (.inr (.inr ⟨ha, hb, by simpa using hd⟩))

namespace RootInduction
variable (E : RootInduction ρ σ S M) {k : Type*} [Field k]
    (T : ToralGenerators k E.endoscopicDatum) (R : TameResultant k D.datum E.endoscopicDatum)

section Evaluation
variable {K : Type*} [Field K] [Algebra k K] {Y : ToralPoint D K}
    {v : Fin (Module.finrank ℤ D.X) → K}

theorem aeval_endoscopicDiscriminant
    (hv : E.endoscopicChart.point k Y = point T v) :
    aeval v (E.endoscopicDiscriminant T) = Y.productOn S := by
  change point T v (rootDiscriminant k E.endoscopicDatum) = _
  rw [← hv]
  exact E.endoscopicChart.point_discriminant k Y

theorem aeval_ambientDiscriminant
    (hv : E.endoscopicChart.point k Y = point T v) :
    aeval v (E.endoscopicChart.ambientDiscriminant T) = Y.rootProduct := by
  let _ := Fintype.ofFinite D.I
  have he := E.endoscopicChart.aeval_ambientDiscriminant T Y
  simp only [hv, point_generator] at he
  exact he

theorem aeval_reducedDiscriminant_sq
    (hv : E.endoscopicChart.point k Y = point T v) :
    aeval v (E.reducedDiscriminant T R) ^ 2 =
      Y.rootProduct * (-1) ^ R.half.card * Y.productOn S := by
  rw [← map_pow, E.reducedDiscriminant_sq T R, map_mul, map_mul,
    E.aeval_ambientDiscriminant T hv, E.aeval_endoscopicDiscriminant T hv, map_pow,
    map_neg, map_one]

end Evaluation

variable [Algebra k (SeparableClosure F)] {v : Fin (Module.finrank ℤ D.X) → SeparableClosure F}

theorem reducedDiscriminant_order
    (hv : E.endoscopicChart.point k Z = point T v) :
    ν (aeval v (E.reducedDiscriminant T R)) + ν (aeval v (E.reducedDiscriminant T R)) =
      ν Z.rootProduct + ν (Z.productOn S) := by
  have h := congrArg ν (E.aeval_reducedDiscriminant_sq T R hv)
  rwa [pow_two, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul,
    AddValuation.map_pow, AddValuation.map_neg, AddValuation.map_one, smul_zero, add_zero] at h

variable [Finite Γ] {π : UnramifiedQuotient F Γ} {b : RegularParameter π ρ S}

/-- A simple intersection allows just four triples of orders, including
the case of a section disjoint from the discriminant. -/
theorem productOrders_of_simple (hb : b.Integral) (hz : toralOrbit S Z = b.val)
    (hv : E.endoscopicChart.Represents (point T v) b)
    (hs : ν (aeval v (E.reducedDiscriminant T R)) ≤ 1) :
    Z.ProductOrders F S M 0 0 0 ∨ Z.ProductOrders F S M 1 1 0 ∨
    Z.ProductOrders F S M 0 2 0 ∨ Z.ProductOrders F S M 0 0 2 := by
  have hS := RegularParameter.integralRootOrders hb hz E.endoscopic_closed.reflect (Set.Subset.refl S)
  have hM := RegularParameter.integralRootOrders hb hz (PairedChamber.levi_closed E.levi).reflect E.subset
  apply hS.cases_of_bound hM
  rw [← E.reducedDiscriminant_order T R (hv Z hz)]
  exact (add_le_add hs hs).trans (by norm_num)

end RootInduction
end Langlands.Endoscopy.Weighted
