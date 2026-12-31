import Langlands.Stabilization.Local.WeightedPadic.IntertwiningCone
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningFourier
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningParameters

/-! # Boundedness of opposite representatives at fixed twisted height -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Weighted TwistPolynomial QuotientIntegration
open Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (L Q : SourceLevi X M)

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G
local notation "β" => rationalPoints.mapEquiv M.α

/-- A height on the ambient group whose product with an unramified character
of the Levi is bounded on representatives of the left quotient. -/
def HasDecay : Prop :=
  ∃ (d : parameters M) (w : G₀ → ℝ) (B : ℝ), (∀ g, 1 ≤ w g) ∧
    (∀ b : ℝ, IsCompact {g | w g ≤ b}) ∧ ∀ v : Q.L.chart.U,
      ∃ y : Q.L.chart.U, y.val * v.val⁻¹ ∈ L.L.chart.U ∧
        ∀ (m : M₀) (a : L.L.chart.U) (k : G₀), k ∈ L.L.chart.K →
          y.val = L.L.chart.i m * a.val * k → ‖(d.val m : ℂ)‖ * w y.val ≤ B

open private action from Langlands.Stabilization.Local.WeightedPadic.IntertwiningCone

namespace HeightBound

private theorem twist_i (m : M₀) : action L (L.L.chart.i m) = L.L.chart.i (β m) := by
  rw [L.L.points, L.L.points]
  change (m ≫ (L.L.levi ≫ L.L.incl).hom.hom) ≫ (adjointAt X.α L.L.z).hom.hom.hom =
    (m ≫ M.α.hom.hom.hom) ≫ (L.L.levi ≫ L.L.incl).hom.hom
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,L.L.twist]

private theorem twist_U (v : L.L.chart.U) : action L v.val ∈ L.L.chart.U := by
  suffices action L v.val = (L.L.chart.adU 1 v).val by rw [this]; exact Subtype.property _
  have h := (rationalTwist X.α).right_eq_left_ad (L.L.chart.j 1) v.val
  rw [← L.L.chart.restrict, L.L.origin, map_one, one_mul] at h
  change L.L.z * rationalPoints.mapEquiv X.α v.val = (L.L.chart.adU 1 v).val * L.L.z at h
  change rationalPoints.map (adjointAt X.α L.L.z).hom v.val = _
  rw [rationalPoints.map_apply, adjointAt, Iso.trans_hom, Grp.comp_hom_hom,
    ← Category.assoc, comp_innerIso_hom]
  exact (mul_inv_eq_iff_eq_mul.mpr h)

private theorem twist_V (hc : CommonLevi L Q) (v : Q.L.chart.U) : action L v.val ∈ Q.L.chart.U := by
  have he := congrFun hc.2.1 1
  rw [L.L.origin,Q.L.origin,map_one,map_one,one_mul,one_mul] at he
  change rationalPoints.map (adjointAt X.α L.L.z).hom v.val ∈ _
  rw [he]
  exact twist_U Q v

variable {L Q}

private def BoundedOnRadical (L Q : SourceLevi X M) (c : M₀ → ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ (m : M₀) (a : L.L.chart.U) (k : G₀), k ∈ L.L.chart.K →
    L.L.chart.i m * a.val * k ∈ Q.L.chart.U → c m ≤ B

private theorem bounded_iterates (hc : CommonLevi L Q) (d : parameters M)
    (hd : BoundedOnRadical L Q (fun m => ‖(d.val m : ℂ)‖)) (i : ℕ) :
    BoundedOnRadical L Q (fun m => ‖(d.val (β^[i] m) : ℂ)‖) := by
  induction i with
  | zero => exact hd
  | succ i ih =>
    obtain ⟨B,hB,hb⟩ := ih
    let S := (action L '' (L.L.chart.K : Set G₀)) * (L.L.chart.K : Set G₀)⁻¹
    have hS : IsCompact S := (L.L.chart.compact.image (action L).continuous).mul L.L.chart.compact.inv
    have hβ : Continuous (β : M₀ → M₀) := continuous_rationalPointMap F M.α.hom.hom.hom
    obtain ⟨C,hC⟩ := ((embedding L).isCompact_preimage hS).bddAbove_image
      (f := fun r : M₀ × L.L.chart.U => ‖(d.val ((β^[i] r.1)⁻¹) : ℂ)‖)
      (by fun_prop)
    refine ⟨B * (|C| + 1), by positivity, fun m a k hk hv => ?_⟩
    obtain ⟨n,b,t,ht,he⟩ := decompose L (action L k)
    have hn : (n,b) ∈ ordinary L ⁻¹' S := by
      change L.L.chart.i n * b.val ∈ S
      have hh := Set.mul_mem_mul (Set.mem_image_of_mem (action L) hk)
        (Set.inv_mem_inv.mpr ht)
      rwa [he, mul_inv_cancel_right] at hh
    obtain ⟨u,hu⟩ := commuteU L n ⟨action L a.val, twist_U L a⟩
    have h' := twist_V L Q hc ⟨_,hv⟩
    change action L (L.L.chart.i m * a.val * k) ∈ _ at h'
    change action L a.val * L.L.chart.i n = _ at hu
    rw [map_mul, map_mul, twist_i, he, ← mul_assoc, ← mul_assoc, mul_assoc _ (action L a.val),
      hu, ← mul_assoc, ← map_mul, mul_assoc _ u.val, ← Subgroup.coe_mul] at h'
    have hb' := hb _ _ _ ht h'
    have hci : ‖(d.val ((β^[i] n)⁻¹) : ℂ)‖ ≤ |C| + 1 :=
      (hC ⟨(n,b),hn,rfl⟩).trans (by linarith [le_abs_self C])
    have hm : ∀ x y : M₀, β^[i] (x * y) = β^[i] x * β^[i] y := by
      intro x y
      clear hb hC hb' hci
      induction i with
      | zero => rfl
      | succ j ih' => rw [Function.iterate_succ_apply', ih', map_mul,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h := mul_le_mul hb' hci (norm_nonneg _) hB.le
    rw [← norm_mul, ← Units.val_mul, ← map_mul, hm, mul_inv_cancel_right] at h
    exact h

omit [Module ℝ E] in
private theorem lower (hc : CommonLevi L Q) (e : HeightImage M.α ≃+ Λ)
    (d : parameters M) (hd : BoundedOnRadical L Q (fun m => ‖(d.val m : ℂ)‖))
    (x : Λ) : ∃ c : ℝ, 0 < c ∧
      ∀ (m : M₀) (a : L.L.chart.U) (k : G₀), k ∈ L.L.chart.K →
        L.L.chart.i m * a.val * k ∈ Q.L.chart.U → e ((twistedHeight M.α).height m) = x →
          c ≤ ‖(d.val m : ℂ)‖ := by
  obtain ⟨n,hn,z,hz⟩ := average e d
  choose B hB hb using fun i => bounded_iterates hc d hd i
  let s := (Finset.range n).erase 0
  have hpos : 0 < ∏ i ∈ s, B i := Finset.prod_pos (fun i _ => hB i)
  refine ⟨‖twistValues z x‖ ^ n / (∏ i ∈ s, B i),
    div_pos (pow_pos (norm_pos_iff.mpr (val_ne z x)) _) hpos, ?_⟩
  intro m a k hk hv he
  rw [div_le_iff₀ hpos, ← he, ← lift_apply, hz,
    ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hn)]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hb i m a k hk hv))
    (norm_nonneg _)

end HeightBound

open HeightBound

omit [Module ℝ E] in
theorem HasDecay.compact (hc : CommonLevi L Q) (h : HasDecay L Q)
    (e : HeightImage M.α ≃+ Λ) (k : Q.L.chart.K) (x : Λ) :
    IsCompact {q : RadQuotient L Q | qHeight L e Q k.val q = x} := by
  obtain ⟨d,w,B,hw,hwc,hB⟩ := h
  have hd : BoundedOnRadical L Q (fun m => ‖(d.val m : ℂ)‖) := by
    refine ⟨|B| + 1, by positivity, fun m a t ht hv => ?_⟩
    obtain ⟨y,hy,hy'⟩ := hB ⟨_,hv⟩
    let f : L.L.chart.U := ⟨_,hy⟩
    obtain ⟨u,hu⟩ := commuteU L m f
    have he : y.val = L.L.chart.i m * (u * a).val * t := by
      rw [Subgroup.coe_mul, ← mul_assoc, ← hu, mul_assoc f.val, mul_assoc f.val]
      exact (inv_mul_cancel_right _ _).symm
    exact (le_mul_of_one_le_right (norm_nonneg _) (hw y.val)).trans
      ((hy' m _ t ht he).trans (by linarith [le_abs_self B]))
  obtain ⟨c,hc',hl⟩ := lower hc e d hd x
  let p := leftQuotientMap (L.L.chart.U.subgroupOf Q.L.chart.U)
  have hi := (Q.L.chart.closed.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hwc (B/c))).image (leftQuotient_isOpenQuotientMap
      (L.L.chart.U.subgroupOf Q.L.chart.U)).continuous
  apply hi.of_isClosed_subset ((qHeight_lc L Q e k.val).isClosed_fiber x)
  intro q hq
  obtain ⟨v,rfl⟩ := Quotient.exists_rep q
  obtain ⟨y,hy,hy'⟩ := hB v
  have he : p v = p y := Quotient.sound (QuotientGroup.rightRel_apply.mpr hy)
  refine ⟨y,?_,he.symm⟩
  change qHeight L e Q k.val (p v) = x at hq
  rw [he] at hq
  change parHeight L e (y.val * k.val) = x at hq
  obtain ⟨m,a,t,ht,hyt⟩ := decompose L y.val
  have hk : k.val ∈ L.L.chart.K := hc.2.2.symm ▸ k.property
  rw [hyt, mul_assoc, parHeight_eq L e m a _ (L.L.chart.K.mul_mem ht hk)] at hq
  have hl' := hl m a t ht (hyt ▸ y.property) hq
  change w y.val ≤ B / c
  rw [le_div_iff₀ hc', mul_comm]
  exact (mul_le_mul_of_nonneg_right hl' (zero_le_one.trans (hw _))).trans (hy' m a t ht hyt)

end Langlands.Stabilization.Local.WeightedPadic.StandardChart
