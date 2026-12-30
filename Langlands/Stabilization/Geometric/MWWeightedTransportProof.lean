import Langlands.Stabilization.Geometric.MWWeightedTransport

/-! # Transporting the quotient integrals -/

noncomputable section

open MeasureTheory Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization

namespace Geometric.WeightedOrbital

variable {G : Type} [Group G] {a : G ≃* G}

private theorem orbit_proj (R : Row G) (x : G) :
    R.orbit (R.proj x) = x⁻¹ * R.element * x := by
  let h := (R.proj x).out * x⁻¹
  have hh : h ∈ R.H :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq (R.proj x)).symm)
  have he : (R.proj x).out = h * x := (inv_mul_cancel_right _ _).symm
  unfold Row.orbit
  rw [he, mul_inv_rev, ← mul_assoc, mul_assoc, mul_assoc, ← mul_assoc R.element,
    ← R.central h hh]
  group

private theorem orbit_transport {R R' : Row G} (d : R.Transport R' a) (q : R.Q) :
    R'.orbit (d.e q) = a (R.orbit q) := by
  have h : R.proj q.out = q := Quotient.out_eq q
  calc
    _ = R'.orbit (d.e (R.proj q.out)) := by rw [h]
    _ = _ := by
      rw [d.quotient, orbit_proj, d.point]
      simp only [Row.orbit, map_mul, map_inv]

private theorem change {R R' : Row G} (d : R.Transport R' a) (f : G → ℂ) :
    R'.value f = R.value (f ∘ a) := by
  let := R.measurable
  let := R'.measurable
  have h : (fun q => R'.integrand f (d.e q)) = R.integrand (f ∘ a) := by
    funext q
    simp only [Row.integrand, orbit_transport d, d.weight, Function.comp_apply]
  unfold Row.value
  rw [d.disc, ← d.measure.integral_comp' (R'.integrand f), h]

private theorem limit_change (L : IntegralFamily a) (f : G → ℂ) :
    L.functional L.right f = L.functional L.left (f ∘ a) := by
  apply congrArg (limUnder L.along)
  funext t
  let := L.finite t
  unfold IntegralFamily.sum
  exact Finset.sum_congr rfl fun j _ => congrArg (L.coeff t j * ·) (change (L.data t j) f)

private theorem at_unit {L : IntegralFamily a} {r : ∀ t, L.index t → Row G}
    {f : G → ℂ} {z : ℂ} (h : L.Evaluates r f z) : z = L.functional r f := by
  have := L.nontrivial
  exact h.2.limUnder_eq.symm

end Geometric.WeightedOrbital

open Langlands.Stabilization.Geometric.WeightedOrbital Descent.GeometricCoefficients.Input

theorem mwWeightedTransport : MWWeightedTransportStatement := by
  intro F _ _ V W base X I Λ P t E E' L
  let J := fun r k f => (L.rows r ((L.τ r).symm k)).functional
    (L.rows r ((L.τ r).symm k)).left (productTest (L.Y r) f)
  let J' := fun r k f => (L.rows r k).functional
    (L.rows r k).right (productTest (L.Y r) f)
  refine ⟨⟨L.Y, L.ambient, L.auxiliary, L.τ, L.factor, J, J', ?_, ?_, ?_⟩,
    rfl, rfl, HEq.rfl, HEq.rfl⟩
  · intro r k
    simpa only [Equiv.apply_symm_apply] using at_unit (L.first r ((L.τ r).symm k))
  · exact fun r k => at_unit (L.second r k)
  · intro r k f
    unfold J' J
    rw [Equiv.symm_apply_apply, limit_change]
    rfl

end Langlands.Stabilization
