import Langlands.LocalField.LocalFieldData
import Langlands.LocalField.RingEquivTransport
import Mathlib.Algebra.Field.Shrink
import Mathlib.Topology.Algebra.Valued.WithVal

/-! # A copy of a nonarchimedean local field in a specified universe -/

set_option autoImplicit false
noncomputable section

open ValuativeRel Filter Topology
universe u v

namespace Langlands.LocalField

/-- A local field identified with the given one by a homeomorphic ring isomorphism. -/
structure Copy (F : Type u) [Field F] [TopologicalSpace F] where
  K : Type v
  [field : Field K]
  [topology : TopologicalSpace K]
  [rel : ValuativeRel K]
  [localField : IsNonarchimedeanLocalField K]
  equiv : K ≃+* F
  continuous : Continuous equiv
  continuous_symm : Continuous equiv.symm

namespace Copy

attribute [instance] field topology rel localField

variable {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]

theorem valuation_eq (C : Copy F) (x : C.K) :
    (LocalFieldData.ofInstances F).discreteValuation (C.equiv x) =
      (LocalFieldData.ofInstances C.K).discreteValuation x :=
  normalizedMultiplicativeValuation_map C.equiv C.continuous C.continuous_symm x

private theorem continuous_of_vlt {K L : Type*} [Field K] [Field L]
    [TopologicalSpace K] [TopologicalSpace L] [ValuativeRel K] [ValuativeRel L]
    [IsValuativeTopology K] [IsValuativeTopology L] (e : K ≃+* L)
    (he : ∀ a b, a <ᵥ b ↔ e a <ᵥ e b) : Continuous e := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine ((IsValuativeTopology.hasBasis_nhds' x).tendsto_iff
    (IsValuativeTopology.hasBasis_nhds' (e x))).mpr ?_
  intro r hr
  obtain ⟨y,rfl⟩ := valuation_surjective r
  obtain ⟨b,rfl⟩ := e.surjective y
  have hb : b ≠ 0 := by intro h; exact hr (by rw [h, map_zero, map_zero])
  refine ⟨valuation K b, (Valuation.zero_iff _).not.mpr hb, fun z hz => ?_⟩
  change valuation L (e z - e x) < valuation L (e b)
  rw [← map_sub, ← (valuation L).vlt_iff_lt, ← he, (valuation K).vlt_iff_lt]
  exact hz

/-- Pull the valuation back to an isomorphic field and use its valuative topology. -/
def ofRingEquiv {B : Type v} [Field B] (e : B ≃+* F) : Copy.{u,v} F := by
  let V := (valuation F).comap e.toRingHom
  let f : WithVal V ≃+* F := (WithVal.equiv V).trans e
  have hv (x y : WithVal V) : x <ᵥ y ↔ f x <ᵥ f y := by
    rw [(WithVal.valuation V).vlt_iff_lt, (valuation F).vlt_iff_lt]
    rfl
  have hf := continuous_of_vlt f hv
  have hg := continuous_of_vlt f.symm (fun x y => by
    simpa only [RingEquiv.apply_symm_apply] using (hv (f.symm x) (f.symm y)).symm)
  let h : WithVal V ≃ₜ F := ⟨f.toEquiv, hf, hg⟩
  let _ : LocallyCompactSpace (WithVal V) := h.locallyCompactSpace_iff.mpr inferInstance
  let _ : ValuativeRel.IsNontrivial (WithVal V) := by
    apply (isNontrivial_iff_isNontrivial (WithVal.valuation V)).mpr
    obtain ⟨x,hx,hy⟩ :=
      ((isNontrivial_iff_isNontrivial (valuation F)).mp inferInstance).exists_val_nontrivial
    obtain ⟨y,rfl⟩ := f.surjective x
    exact ⟨⟨y,hx,hy⟩⟩
  let _ : IsNonarchimedeanLocalField (WithVal V) := ⟨⟩
  exact { K := WithVal V, equiv := f, continuous := hf, continuous_symm := hg }

/-- A small copy, including when the prescribed universe is larger than the original. -/
def small (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [Small.{v} F] : Copy.{u,v} F :=
  ofRingEquiv (Shrink.ringEquiv.{v} F)

end Copy
end Langlands.LocalField
