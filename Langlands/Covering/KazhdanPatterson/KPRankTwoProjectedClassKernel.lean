import Langlands.Covering.KazhdanPatterson.KPRankTwoRationalClassKernel

noncomputable section
open MeasureTheory Set
open scoped CompactlySupported Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {A G H : Type*} [Group A] [Group G] [Group H] (Δ : Subgroup H)
  (p : G →* H) (hs : Function.Surjective p) (σ : A →* G)

/-- The contribution of one rational class on the base quotient, using a lift of a
representative of the point. -/
def projectedClassKernel (u : G → ℂ) (D : ConjClasses A) (q : LeftQuotient Δ) : ℂ :=
  let g := Function.surjInv hs q.out
  ∑' x : {x : A // ConjClasses.mk x = D}, u (g⁻¹ * σ x.val * g)

private def classPerm (D : ConjClasses A) (a : A) :
    Equiv.Perm {x : A // ConjClasses.mk x = D} where
  toFun x := ⟨a⁻¹ * x.val * a, Eq.trans (ConjClasses.mk_eq_mk_iff_isConj.mpr
    (isConj_iff.mpr ⟨a⁻¹,by rw [inv_inv]⟩)).symm x.property⟩
  invFun x := ⟨a * x.val * a⁻¹, Eq.trans (ConjClasses.mk_eq_mk_iff_isConj.mpr
    (isConj_iff.mpr ⟨a,rfl⟩)).symm x.property⟩
  left_inv x := Subtype.ext (by dsimp; group)
  right_inv x := Subtype.ext (by dsimp; group)

variable {Δ p σ} {ι : A →* H} (hΔ : ι.range = Δ) (hp : ∀ x, p (σ x) = ι x)
  (hz : p.ker ≤ Subgroup.center G)

include hΔ hp hz in
/-- Any lift of any representative can be used in the class sum. -/
theorem projectedClassKernel_mk (u : G → ℂ) (D : ConjClasses A) (g : G) :
    projectedClassKernel Δ p hs σ u D (leftQuotientMap Δ (p g)) =
      ∑' x : {x : A // ConjClasses.mk x = D}, u (g⁻¹ * σ x.val * g) := by
  let q := leftQuotientMap Δ (p g)
  let y := Function.surjInv hs q.out
  have hq : q.out * (p g)⁻¹ ∈ Δ :=
    (LeftCosetSpace.mk_eq_mk_iff Δ (p g) q.out).mp (Quotient.out_eq q).symm
  obtain ⟨a,ha⟩ : q.out * (p g)⁻¹ ∈ ι.range := hΔ.symm ▸ hq
  have hker : y * (σ a * g)⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hp, ha, inv_mul_cancel_right]
    exact mul_inv_eq_one.mpr (Function.surjInv_eq hs _)
  have hc (x : A) : y⁻¹ * σ x * y = (σ a * g)⁻¹ * σ x * (σ a * g) := by
    have h := Subgroup.mem_center_iff.mp (hz hker) (σ x)
    calc
      _ = y⁻¹ * (σ x * (y * (σ a * g)⁻¹)) * (σ a * g) := by group
      _ = _ := by rw [h]; group
  refine Eq.trans ?_ ((classPerm D a).tsum_eq (fun x => u (g⁻¹ * σ x.val * g)))
  apply tsum_congr
  intro x
  change u (y⁻¹ * σ x.val * y) = u (g⁻¹ * σ (a⁻¹ * x.val * a) * g)
  rw [hc,map_mul,map_mul,map_inv,mul_inv_rev]
  simp only [mul_assoc]

include hΔ hp in
/-- For an orbit function factoring through the base centralizer, the projected
class sum is its periodization by the base rational group. -/
theorem projectedClassKernel_eq_series (hi : Function.Injective ι) (Z : Subgroup H) (δ : A)
    (hZ : ∀ g, g ∈ Z ↔ g⁻¹ * ι δ * g = ι δ) (u : G → ℂ)
    {f : LeftQuotient Z → ℂ} (hf : ∀ g, f (leftQuotientMap Z (p g)) = u (g⁻¹ * σ δ * g)) :
    projectedClassKernel Δ p hs σ u (ConjClasses.mk δ) = rationalOrbitSeries Δ Z f := by
  let r := fun g : H => g⁻¹ * ι δ * g
  let t := fun g : H => f (leftQuotientMap Z g)
  have hrt : t.FactorsThrough r := by
    intro a b hab
    apply congrArg f
    apply (LeftCosetSpace.mk_eq_mk_iff Z a b).mpr
    rw [hZ]
    change a⁻¹ * ι δ * a = b⁻¹ * ι δ * b at hab
    calc
      _ = a * (b⁻¹ * ι δ * b) * a⁻¹ := by group
      _ = _ := by rw [← hab]; group
  let v : H → ℂ := Function.extend r t 0
  have hv (g : H) : f (leftQuotientMap Z g) = v (g⁻¹ * ι δ * g) := (hrt.extend_apply 0 g).symm
  rw [← rationalClassKernel_eq_series hi hΔ Z δ hZ v hv]
  funext q
  apply tsum_congr
  intro x
  obtain ⟨a,ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp x.property.symm)
  let y := Function.surjInv hs q.out
  have h := (hf (σ a⁻¹ * y)).symm.trans (hv (p (σ a⁻¹ * y)))
  have hy : p y = q.out := Function.surjInv_eq hs _
  rw [map_mul p, hp, hy, map_inv σ, map_inv ι, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv] at h
  change u (y⁻¹ * σ x.val * y) = v (q.out⁻¹ * ι x.val * q.out)
  rw [← ha, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
  simpa only [mul_assoc] using h

end Langlands.KazhdanPatterson.RankTwoMoments
