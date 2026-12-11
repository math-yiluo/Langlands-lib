import Langlands.Representation.RealReductive.CartanThetaConjugacy
import Langlands.Representation.RealReductive.CartanWeylSubgroup
import Langlands.Representation.RealReductive.EllipticCartanStructure
import Langlands.Representation.RealReductive.RegularCartanIncidence
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # The centralizer of almost every regular Cartan element -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped _root_.Topology Langlands.RealReductive

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

private theorem mem_cartanSubgroup_of_centralizer_mem_nhds (hI : R.IsInnerType)
    (h𝔥 : R.IsCartanSubalgebra 𝔥) (a : R.zeroGroup)
    (hN : {h : R.cartanSubgroup 𝔥 | Commute a (h : R.zeroGroup)} ∈ 𝓝 1) :
    a ∈ R.cartanSubgroup 𝔥 := by
  intro Y hY
  obtain ⟨Y₀, hY₀𝔥, hY₀, A, hA, rfl⟩ := exists_add_lieSplitComponent hI h𝔥 hY
  rw [map_add, R.adjoint_eq_self_of_mem_lieSplitComponent hI _ hA]
  congr 1
  let e (t : ℝ) : R.cartanSubgroup 𝔥 :=
    ⟨⟨R.exp (t • Y₀), hY₀ t⟩, exp_smul_mem_cartanSubgroup h𝔥 hY₀𝔥 hY₀ t⟩
  have he : Continuous e :=
    (R.continuous_exp.comp (continuous_id.smul continuous_const)).subtype_mk _ |>.subtype_mk _
  have he₀ : e 0 = 1 := by
    apply Subtype.ext (Subtype.ext _)
    change R.exp ((0 : ℝ) • Y₀) = 1
    simp
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, Commute a (e t : R.zeroGroup) :=
    he.tendsto' 0 1 he₀ hN
  have hExp : (fun t : ℝ => R.exp (t • R.adjoint (a : G) Y₀)) =ᶠ[𝓝 0]
      fun t => R.exp (t • Y₀) := by
    filter_upwards [hNear] with t ht
    rw [← LinearEquiv.map_smul, R.exp_adjoint_eq]
    have hc := congrArg Subtype.val ht.eq
    change (a : G) * R.exp (t • Y₀) = R.exp (t • Y₀) * (a : G) at hc
    rw [hc, mul_inv_cancel_right]
  have h₁ := R.hasDerivAt_toUnits_exp_smul (R.adjoint (a : G) Y₀)
  have h₂ := R.hasDerivAt_toUnits_exp_smul Y₀
  exact Subtype.ext ((h₁.congr_of_eventuallyEq
    (hExp.fun_comp (fun g : G => (R.toUnits g : 𝔸))).symm).unique h₂)

private theorem ae_not_commute_of_not_mem_cartanSubgroup (hI : R.IsInnerType)
    (h𝔥 : R.IsCartanSubalgebra 𝔥) (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure]
    {a : R.zeroGroup} (ha : a ∉ R.cartanSubgroup 𝔥) :
    ∀ᵐ h : R.cartanSubgroup 𝔥 ∂μH, ¬ Commute a (h : R.zeroGroup) := by
  let H := R.cartanSubgroup 𝔥
  let C := (Subgroup.centralizer {a}).comap H.subtype
  have hC (h : H) : h ∈ C ↔ Commute a (h : R.zeroGroup) :=
    Subgroup.mem_centralizer_singleton_iff.trans ⟨Eq.symm, Eq.symm⟩
  suffices hnull : μH (C : Set H) = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with h hh hc
    exact hh ((hC h).mpr hc)
  by_contra hn
  have : T2Space G := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have : LocallyCompactSpace H := (R.isClosed_cartanSubgroup 𝔥).locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  have hClosed : IsClosed (C : Set H) := by
    have he : (C : Set H) = {h : H | (a * (h : R.zeroGroup)) = (h : R.zeroGroup) * a} := by
      ext h
      exact hC h
    rw [he]
    exact isClosed_eq (continuous_const.mul continuous_subtype_val)
      (continuous_subtype_val.mul continuous_const)
  have hNear := div_mem_nhds_one_of_haar_pos μH (C : Set H) hClosed.measurableSet
    (pos_iff_ne_zero.mpr hn)
  apply ha (mem_cartanSubgroup_of_centralizer_mem_nhds hI h𝔥 a _)
  apply Filter.mem_of_superset hNear
  rintro h ⟨x, hx, y, hy, rfl⟩
  exact (hC (x / y)).mp (C.div_mem hx hy)

/-- In the norm-one group, the centralizer of Haar-almost every element of
a Cartan subgroup is contained in the Cartan subgroup. -/
theorem ae_centralizer_le_cartanSubgroup (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsCartanSubalgebra 𝔥) (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] :
    ∀ᵐ h : R.cartanSubgroup 𝔥 ∂μH,
      Subgroup.centralizer {(h : R.zeroGroup)} ≤ R.cartanSubgroup 𝔥 := by
  classical
  let H := R.cartanSubgroup 𝔥
  let N := Subgroup.normalizer (H : Set R.zeroGroup)
  let W := R.cartanWeylGroup 𝔥
  have hI := connectedRealPointsInnerType 𝔸 G R hR
  let : Finite W := R.finite_cartanWeylGroup_of_innerType hI h𝔥
  let r (w : W) : N := Quotient.out w
  have hae : ∀ᵐ h : H ∂μH, ∀ w : W, Commute (r w : R.zeroGroup) (h : R.zeroGroup) →
      (r w : R.zeroGroup) ∈ H := by
    apply ae_all_iff.mpr
    intro w
    by_cases hw : (r w : R.zeroGroup) ∈ H
    · exact ae_of_all _ fun _ _ => hw
    · filter_upwards [ae_not_commute_of_not_mem_cartanSubgroup hI h𝔥 μH hw] with h hh hc
      exact (hh hc).elim
  filter_upwards [hae, R.ae_isRegular_cartanSubgroup hR h𝔥 μH] with h hRep hReg
  intro a ha
  have haN : a ∈ N := by
    have hN := R.centralizer_le_normalizer_cartanSubgroup_fixedSubalgebra hR hReg ha
    simpa only [← R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR hReg h𝔥 h.property] using hN
  let n : N := ⟨a, haN⟩
  let w : W := (n : R.cartanWeylGroup 𝔥)
  have he : ((r w : N) : R.cartanWeylGroup 𝔥) = n := Quotient.out_eq w
  have hm : a * (r w : R.zeroGroup)⁻¹ ∈ H := by
    have hn := QuotientGroup.eq_iff_div_mem.mp he.symm
    change (a / (r w : R.zeroGroup)) ∈ H at hn
    simpa only [div_eq_mul_inv] using hn
  have hc : Commute a (h : R.zeroGroup) := Subgroup.mem_centralizer_singleton_iff.mp ha
  have hc' := (R.commute_of_mem_cartanSubgroup hR h𝔥 hm h.property).inv_left.mul_left hc
  rw [show (a * (r w : R.zeroGroup)⁻¹)⁻¹ * a = (r w : R.zeroGroup) by group] at hc'
  rw [show a = (a * (r w : R.zeroGroup)⁻¹) * (r w : R.zeroGroup) by group]
  exact H.mul_mem hm (hRep w hc')

end Langlands.RealReductive.RealReductiveGroup
