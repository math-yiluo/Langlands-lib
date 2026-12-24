import Langlands.Stabilization.Geometric.UnipotentTensorCoordinates
import Langlands.Stabilization.Geometric.TransferRows

/-! # Completeness of the extended product rows -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientCase.Enlargement

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {Y : A.Enlargement S}

/-- At the extra places the extended orbital integrals span the ordinary ones. -/
def SpansOrbital (Y : A.Enlargement S) : Prop :=
  ∀ k, Y.P.orbital k ∈ Submodule.span ℂ (Set.range Y.I.stableOrbital)

theorem SpansOrbital.inverseRow (hs : Y.SpansOrbital) (hi : LinearIndependent ℂ Y.P.orbital)
    (k : A.Z.unramifiedClasses A.V S) :
    ∃ c : Y.I.Stable →₀ ℂ, ∀ t, (∑ l ∈ c.support, c l * Y.I.transferRow l t) =
      Finsupp.single k (1 : ℂ) t := by
  have hk := hs k
  rw [← Finsupp.range_linearCombination] at hk
  obtain ⟨c,hc⟩ := hk
  refine ⟨c, fun t => ?_⟩
  have he := congrArg (orbitalCoordinate (Y := Y) hi t) hc
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    orbitalCoordinate_stable, smul_eq_mul, orbitalCoordinate_orbital] at he
  rw [he, Finsupp.single_apply]

namespace OrdinaryProducts

variable (hp : Y.OrdinaryProducts) (hi : LinearIndependent ℂ Y.P.orbital) (hs : Y.SpansOrbital)
    (hr : TransferRowsStatement.{u})

include hp hr in
theorem product_of_mem (δ : A.D.ΔE) (l : Y.I.Stable) {a : Y.D.Γ}
    (ha : a ∈ (Y.D.transfer (Y.I.productE δ l)).support) :
    ∃ t : A.D.Γ × A.Z.unramifiedClasses A.V S, Y.I.product t.1 t.2 = a := by
  obtain ⟨p,j⟩ := a
  obtain rfl : p = (Y.I.productE δ l).1 := (hr Y.D).1 _ _ ha
  obtain ⟨i,k,h⟩ := hp δ l j
  exact ⟨(⟨δ.1,i⟩,k),h⟩

include hp hi hs hr in
theorem single_product (μ : A.D.Γ) (k : A.Z.unramifiedClasses A.V S) :
    ∃ c : Y.I.Stable →₀ ℂ,
      (∑ δ ∈ (A.D.inverse μ).support, ∑ l ∈ c.support,
        (A.D.inverse μ δ * c l) • Y.D.transfer (Y.I.productE δ l)) =
          Finsupp.single (Y.I.product μ k) 1 := by
  obtain ⟨c,hc⟩ := hs.inverseRow hi k
  refine ⟨c, ?_⟩
  ext a
  change (Finsupp.lapply a : (Y.D.Γ →₀ ℂ) →ₗ[ℂ] ℂ) _ = _
  simp only [map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul]
  by_cases h : ∃ t : A.D.Γ × A.Z.unramifiedClasses A.V S, Y.I.product t.1 t.2 = a
  · obtain ⟨⟨ν,t⟩, rfl⟩ := h
    have he : Y.I.product μ k = Y.I.product ν t ↔ μ = ν ∧ k = t := by
      constructor
      · intro h'
        have hpair : (μ,k) = (ν,t) := Y.I.product_injective h'
        exact Prod.mk.inj hpair
      · rintro ⟨rfl,rfl⟩
        rfl
    change (∑ δ ∈ (A.D.inverse μ).support, ∑ l ∈ c.support,
      (A.D.inverse μ δ * c l) * Y.D.transfer (Y.I.productE δ l) (Y.I.product ν t)) = _
    calc
      _ = (∑ δ ∈ (A.D.inverse μ).support, A.D.inverse μ δ * A.D.transfer δ ν) *
            (∑ l ∈ c.support, c l * Y.I.transferRow l t) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro δ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [hp.transfer hi δ l]
        ring
      _ = _ := by
        rw [(hr A.D).2.2.2.2.1, hc]
        simp only [Finsupp.single_apply, he]
        by_cases e : k = t <;> simp [e]
  · rw [Finsupp.single_eq_of_ne (show a ≠ Y.I.product μ k from fun e => h ⟨(μ,k),e.symm⟩)]
    refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun l _ => ?_
    have hn : a ∉ (Y.D.transfer (Y.I.productE δ l)).support :=
      fun ha => h (hp.product_of_mem hr δ l ha)
    rw [Finsupp.notMem_support_iff.mp hn, mul_zero]

include hp hi hs hr in
theorem product_of_inverse_mem (μ : A.D.Γ) (k : A.Z.unramifiedClasses A.V S) (d : Y.D.ΔE)
    (hd : d ∈ (Y.D.inverse (Y.I.product μ k)).support) :
    ∃ t : A.D.ΔE × Y.I.Stable, Y.I.productE t.1 t.2 = d := by
  by_contra hn
  obtain ⟨c,hc⟩ := hp.single_product hi hs hr μ k
  let L := Finsupp.linearCombination ℂ (fun a : Y.D.Γ => Y.D.inverse a d)
  have hzero (δ : A.D.ΔE) (l : Y.I.Stable) : L (Y.D.transfer (Y.I.productE δ l)) = 0 := by
    change (∑ a ∈ (Y.D.transfer (Y.I.productE δ l)).support,
      Y.D.transfer (Y.I.productE δ l) a * Y.D.inverse a d) = 0
    rw [(hr Y.D).2.2.2.2.2, Finsupp.single_eq_of_ne (show d ≠ Y.I.productE δ l from
      fun e => hn ⟨(δ,l),e.symm⟩)]
  apply Finsupp.mem_support_iff.mp hd
  have he := congrArg L hc
  simp only [map_sum, map_smul, hzero, smul_zero, Finset.sum_const_zero] at he
  rw [show L (Finsupp.single (Y.I.product μ k) 1) = Y.D.inverse (Y.I.product μ k) d by
    simp [L]] at he
  exact he.symm

include hp hi hs hr in
theorem product_of_entry (d : Y.D.ΔE) (μ : A.D.Γ) (k : A.Z.unramifiedClasses A.V S)
    (hn : Y.D.transfer d (Y.I.product μ k) ≠ 0) :
    ∃ t : A.D.ΔE × Y.I.Stable, Y.I.productE t.1 t.2 = d := by
  have hd := (hr Y.D).1 d _ (Finsupp.mem_support_iff.mpr hn)
  have hγ := (hr Y.D).2.2.2.2.1 (Y.I.product μ k) (Y.I.product μ k)
  rw [Finsupp.single_eq_same] at hγ
  obtain ⟨η,hη,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hγ.trans_ne one_ne_zero)
  obtain ⟨⟨δ,l⟩,rfl⟩ := hp.product_of_inverse_mem hi hs hr μ k η hη
  have hδ := (hr Y.D).2.1 _ _ hη
  have he := (hr Y.D).2.2.2.2.2 d d
  rw [Finsupp.single_eq_same] at he
  obtain ⟨a,ha,ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.trans_ne one_ne_zero)
  have hii := right_ne_zero_of_mul ha'
  have hap : a.1 = (Y.I.productE δ l).1 := ((hr Y.D).1 _ _ ha).trans (hδ.trans hd).symm
  obtain ⟨p,j⟩ := a
  obtain rfl : p = (Y.I.productE δ l).1 := hap
  obtain ⟨i,t,ht⟩ := hp δ l j
  rw [← ht] at hii
  exact hp.product_of_inverse_mem hi hs hr _ _ d (Finsupp.mem_support_iff.mpr hii)

include hp hi hs hr in
theorem productLaws (q : A.ζ.Part S) : Y.ProductLaws q := by
  refine ⟨hp.transfer hi, ?_⟩
  intro x hx μ k
  by_contra hn
  exact hx (hp.product_of_entry hi hs hr _ μ k hn)

end OrdinaryProducts
end Langlands.Stabilization.Geometric.CoefficientCase.Enlargement
