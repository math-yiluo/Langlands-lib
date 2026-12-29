import Langlands.Endoscopy.Weighted.ReferenceInertiaSplitting
import Langlands.Endoscopy.Weighted.WeylGaloisSplitting
import Mathlib.Algebra.Ring.Periodic

/-! # Periodic splitting by correction of a Frobenius lift -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.InertiaSplitting
open groupCohomology Extension Multiplicative

variable {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
  {f : G × G → M} (hf : IsMulCocycle₂ f) (d : InertiaSplitting f)

/-- Modify the lift so that its n-th power has scalar one when the
cyclic norm of `b` is the scalar of the original n-th power. -/
def liftBy (b : M) : Extension hf := ⟨d.φ,b⁻¹⟩

variable (b : M) (hb : ∀ i, d.degree i = 1 → i • b = b)

theorem liftBy_proj (k : ℤ) : (d.liftBy hf b ^ k).base = d.φ ^ k := by
  change proj hf (d.liftBy hf b ^ k) = _
  rw [map_zpow]
  rfl

theorem liftBy_scalar (n : ℕ) :
    (d.liftBy hf b ^ n).scalar = (sectionOf hf d.φ ^ n).scalar /
      ∏ i ∈ Finset.range n, d.φ ^ i • b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (d.liftBy hf b ^ n).base = d.φ ^ n := by
      change proj hf (d.liftBy hf b ^ n) = _
      rw [map_pow]
      rfl
    have hq : (sectionOf hf d.φ ^ n).base = d.φ ^ n := by
      change proj hf (sectionOf hf d.φ ^ n) = _
      rw [map_pow]
      rfl
    rw [pow_succ,pow_succ (sectionOf hf d.φ),scalar_mul,scalar_mul,hp,hq,ih,
      Finset.prod_range_succ]
    simp only [liftBy,sectionOf,smul_inv',smul_one,mul_one,div_eq_mul_inv,mul_inv]
    ac_rfl

include hb in
theorem liftBy_carries : d.carries hf (d.liftBy hf b) := by
  intro i hi
  have hj : d.degree (d.φ⁻¹ * i * d.φ) = 1 := by
    rw [map_mul,map_mul,map_inv,hi,mul_one,inv_mul_cancel]
  refine ⟨_,hj,Extension.ext ?_ ?_⟩
  · change i * d.φ = d.φ * (d.φ⁻¹ * i * d.φ)
    group
  · simp only [scalar_mul,sectionOf,liftBy,smul_inv',hb i hi,smul_one,d.left i hi,
      d.right _ hj,mul_one,one_mul]

private theorem inverse_carries {a : Extension hf} (ha : d.carries hf a) : d.carries hf a⁻¹ := by
  intro i hi
  let j := a.base * i * a.base⁻¹
  have hj : d.degree j = 1 := by simp [j,hi]
  obtain ⟨k,_,h⟩ := ha j hj
  have hk : k = i := by
    have e := congrArg Extension.base h
    change j * a.base = a.base * k at e
    apply mul_left_cancel (a := a.base)
    rw [← e]
    simp [j,mul_assoc]
  subst k
  refine ⟨j,hj,?_⟩
  apply mul_right_cancel (b := a)
  rw [mul_assoc,inv_mul_cancel,mul_one,mul_assoc,h,inv_mul_cancel_left]

/-- Scalar of the corrected lift at an integral degree. -/
def component (k : ℤ) := (d.liftBy hf b ^ k).scalar

include hb in
theorem component_law (g h : G) :
    d.component hf b (d.degree (g * h)).toAdd =
      d.component hf b (d.degree g).toAdd * g • d.component hf b (d.degree h).toAdd * f (g,h) := by
  let P (w : G) := d.liftBy hf b ^ (d.degree w).toAdd
  let s (w : G) := P w * sectionOf hf (d.residual hf w)
  have over (w : G) : (s w).base = w := by
    have he : (P w).base = proj hf (d.power hf w) := by
      rw [power,map_zpow]
      exact d.liftBy_proj hf b _
    unfold s
    rw [base_mul,he]
    exact mul_inv_cancel_left _ _
  have scalar (w : G) : (s w).scalar = d.component hf b (d.degree w).toAdd := by
    unfold s
    rw [scalar_mul]
    simp only [sectionOf,smul_one,d.right _ (d.inertia hf w),mul_one]
    rfl
  have hc := d.liftBy_carries hf b hb
  have hp : d.carries hf (P h) := zpow_induction_left (P := d.carries hf)
    (fun i hi => ⟨i,hi,by simp⟩) (fun _ H => d.carry_mul hf hc H)
    (fun _ H => d.carry_mul hf (inverse_carries hf d hc) H) _
  obtain ⟨j,hj,he⟩ := hp _ (d.inertia hf g)
  have hprod : sectionOf hf j * sectionOf hf (d.residual hf h) =
      sectionOf hf (j * d.residual hf h) := by
    refine Extension.ext rfl ?_
    simp only [scalar_mul,sectionOf,smul_one,d.left j hj,mul_one]
  have hm : P (g * h) = P g * P h := by simp only [P,map_mul,toAdd_mul,zpow_add]
  have e : s g * s h = P (g * h) * sectionOf hf (j * d.residual hf h) := by
    unfold s
    rw [hm,mul_assoc,← mul_assoc (sectionOf _ _),he,mul_assoc (P h),hprod,mul_assoc]
  have hbase := congrArg Extension.base e
  rw [base_mul,over,over,base_mul] at hbase
  have hbase := (over (g * h)).trans hbase
  change (P (g * h)).base * d.residual hf (g * h) =
    (P (g * h)).base * (j * d.residual hf h) at hbase
  have hmul : s (g * h) = s g * s h := by rw [e]; unfold s; rw [mul_left_cancel hbase]
  rw [← scalar,hmul,scalar_mul,over,over,scalar,scalar]

theorem periodic {n : ℕ} (hr : ∀ g, f (g,d.φ ^ n) = 1)
    (hn : (∏ i ∈ Finset.range n, d.φ ^ i • b) = (sectionOf hf d.φ ^ n).scalar) :
    Function.Periodic (d.component hf b) (n : ℤ) := by
  intro k
  have hp : (d.liftBy hf b ^ n).base = d.φ ^ n := by
    simpa only [zpow_natCast] using d.liftBy_proj hf b (n : ℤ)
  unfold component
  rw [zpow_add,zpow_natCast,scalar_mul,hp,d.liftBy_scalar,hn,div_self',smul_one,hr,mul_one,mul_one]

include hb in
/-- The norm equation makes the primitive factor through the finite
residue degree. Thus it extends along any projection carrying that degree. -/
theorem extends_primitive {Γ : Type*} [TopologicalSpace Γ] {π : G → Γ} {n : ℕ}
    (hr : ∀ g, f (g,d.φ ^ n) = 1)
    (hn : (∏ i ∈ Finset.range n, d.φ ^ i • b) = (sectionOf hf d.φ ^ n).scalar)
    (he : ExtendsLocally π (fun g => (d.degree g).toAdd % (n : ℤ))) :
    ∃ v : G → M, ExtendsLocally π v ∧ ∀ g h, g • v h / v (g * h) * v g = f (g,h) := by
  refine ⟨fun g => (d.component hf b (d.degree g).toAdd)⁻¹, ?_, fun g h => ?_⟩
  · have hper := d.periodic hf b hr hn
    have hmod (k : ℤ) : d.component hf b (k % (n : ℤ)) = d.component hf b k := by
      rw [Int.emod_def,mul_comm]
      exact hper.sub_int_mul_eq _
    simpa only [hmod] using he.comp (fun k => (d.component hf b k)⁻¹)
  · rw [smul_inv',div_inv_eq_mul,d.component_law hf b hb]
    rw [mul_comm (d.component hf b (d.degree g).toAdd),← mul_assoc,← mul_assoc,
      inv_mul_cancel,one_mul,mul_comm (d.component hf b (d.degree g).toAdd),mul_inv_cancel_right]

end Langlands.Endoscopy.Weighted.WeylCup.InertiaSplitting
