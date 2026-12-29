import Langlands.Endoscopy.Weighted.WeylReflectionLift

/-! # Splitting a reference extension over integral degrees -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open groupCohomology Extension Multiplicative

variable {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
  {f : G × G → M} (hf : IsMulCocycle₂ f)

/-- A lift of degree one, with both mixed terms of the cocycle trivial
on inertia. The action on the coefficient module may be nontrivial. -/
structure InertiaSplitting (f : G × G → M) where
  degree : G →* Multiplicative ℤ
  φ : G
  lift : degree φ = ofAdd 1
  left : ∀ i, degree i = 1 → ∀ g, f (i,g) = 1
  right : ∀ i, degree i = 1 → ∀ g, f (g,i) = 1

namespace InertiaSplitting
variable (d : InertiaSplitting f)

def carries (a : Extension hf) : Prop := ∀ i, d.degree i = 1 →
  ∃ j, d.degree j = 1 ∧ sectionOf hf i * a = a * sectionOf hf j

theorem carry (g : G) : d.carries hf (sectionOf hf g) := by
  intro i hi
  refine ⟨g⁻¹ * i * g,by rw [map_mul,map_mul,map_inv,hi,mul_one,inv_mul_cancel],?_⟩
  apply Extension.ext
  · change i * g = g * (g⁻¹ * i * g)
    group
  · have hj : d.degree (g⁻¹ * i * g) = 1 := by
      rw [map_mul,map_mul,map_inv,hi,mul_one,inv_mul_cancel]
    simp only [scalar_mul,sectionOf,smul_one,d.left i hi,d.right _ hj]

theorem carry_inv (g : G) : d.carries hf (sectionOf hf g)⁻¹ := by
  intro i hi
  let j := g * i * g⁻¹
  have hj : d.degree j = 1 := by simp [j,hi]
  obtain ⟨k,_,h⟩ := d.carry hf g j hj
  have hk : k = i := by
    have e := congrArg Extension.base h
    change j * g = g * k at e
    apply mul_left_cancel (a := g)
    rw [← e]
    simp [j,mul_assoc]
  subst k
  refine ⟨j,hj,?_⟩
  apply mul_right_cancel (b := sectionOf hf g)
  rw [mul_assoc,inv_mul_cancel,mul_one,mul_assoc,h,inv_mul_cancel_left]

theorem carry_mul {a b : Extension hf} (ha : d.carries hf a) (hb : d.carries hf b) :
    d.carries hf (a * b) := by
  intro i hi
  obtain ⟨j,hj,e⟩ := ha i hi
  obtain ⟨k,hk,e'⟩ := hb j hj
  exact ⟨k,hk,by rw [← mul_assoc,e,mul_assoc,e',mul_assoc]⟩

def power (g : G) : Extension hf := sectionOf hf d.φ ^ (d.degree g).toAdd

theorem power_mul (g h : G) : d.power hf (g * h) = d.power hf g * d.power hf h := by
  rw [power,power,power,map_mul,toAdd_mul,zpow_add]

theorem power_carries (g : G) : d.carries hf (d.power hf g) := by
  exact zpow_induction_left (P := d.carries hf) (fun i hi => ⟨i,hi,by simp⟩)
    (fun _ h => d.carry_mul hf (d.carry hf _) h)
    (fun _ h => d.carry_mul hf (d.carry_inv hf _) h) _

def residual (g : G) := (proj hf (d.power hf g))⁻¹ * g

theorem inertia (g : G) : d.degree (d.residual hf g) = 1 := by
  rw [residual,map_mul,map_inv,power,map_zpow,map_zpow]
  change (d.degree d.φ ^ (d.degree g).toAdd)⁻¹ * d.degree g = 1
  rw [d.lift,← ofAdd_zsmul,zsmul_eq_mul,mul_one,Int.cast_id,ofAdd_toAdd,inv_mul_cancel]

def split (g : G) : Extension hf := d.power hf g * sectionOf hf (d.residual hf g)

theorem over (g : G) : (d.split hf g).base = g := by
  change proj hf (d.split hf g) = g
  rw [split,map_mul]
  exact mul_inv_cancel_left _ _

theorem split_mul (g h : G) : d.split hf (g * h) = d.split hf g * d.split hf h := by
  obtain ⟨j,hj,he⟩ := d.power_carries hf h _ (d.inertia hf g)
  have hprod : sectionOf hf j * sectionOf hf (d.residual hf h) =
      sectionOf hf (j * d.residual hf h) := by
    refine Extension.ext ?_ ?_
    · rfl
    simp only [scalar_mul,sectionOf,smul_one,d.left j hj,mul_one]
  have e : d.split hf g * d.split hf h = d.power hf (g * h) * sectionOf hf (j * d.residual hf h) := by
    rw [split,split,d.power_mul,mul_assoc,← mul_assoc (sectionOf _ _),he,
      mul_assoc (d.power hf h),hprod,mul_assoc]
  have hbase := congrArg Extension.base e
  rw [base_mul,d.over,d.over,base_mul] at hbase
  have hbase := (d.over hf (g * h)).trans hbase
  change (d.power hf (g * h)).base * d.residual hf (g * h) =
    (d.power hf (g * h)).base * (j * d.residual hf h) at hbase
  rw [e,split,mul_left_cancel hbase]

include d hf in
theorem coboundary : IsMulCoboundary₂ f := by
  refine ⟨fun g => (d.split hf g).scalar⁻¹,fun g h => ?_⟩
  change g • (d.split hf h).scalar⁻¹ / (d.split hf (g * h)).scalar⁻¹ * (d.split hf g).scalar⁻¹ = f (g,h)
  rw [smul_inv',div_inv_eq_mul,d.split_mul,scalar_mul,d.over,d.over]
  rw [mul_comm (d.split hf g).scalar,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,
    mul_comm (d.split hf g).scalar,mul_inv_cancel_right]

end InertiaSplitting
end Langlands.Endoscopy.Weighted.WeylCup
