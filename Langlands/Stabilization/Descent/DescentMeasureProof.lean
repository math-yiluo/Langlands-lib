import Langlands.Stabilization.Descent.DescentMeasure

/-! # The integral product, the adelic quotient and the obstruction index -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global DescentDiagram DescentFibre Tamagawa MeasureTheory
open scoped Classical RestrictedProduct

namespace DescentMeasure

variable {F : Type} [Field F] (V : Finset (Place F))

private lemma outsideEquiv (hV : ∀ v, (Sum.inl v : Place F) ∈ V)
    (J : Place F → Type) [∀ v, CommGroup (J v)] (K : ∀ v, Subgroup (J v)) :
    ∃ e : (∀ v : Outside V, K (.inr v.val)) ≃* integralSubgroup K V,
      ∀ x (v : Outside V), (e x).val (.inr v.val) = (x v).val := by
  let r : integralSubgroup K V →* (∀ v : Outside V, K (.inr v.val)) :=
    { toFun := fun a v => ⟨a.val (.inr v.val), a.property.1 _⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hi : Function.Injective r := by
    intro x y h
    apply Subtype.ext
    apply RestrictedProduct.ext
    intro v
    by_cases hv : v ∈ V
    · exact (x.property.2 v hv).trans (y.property.2 v hv).symm
    cases v with
    | inl w => exact (hv (hV w)).elim
    | inr w => exact congrArg Subtype.val (congrFun h ⟨w, hv⟩)
  have hs : Function.Surjective r := by
    intro x
    let a : ∀ v, K v := fun v => match v with
      | .inl _ => 1
      | .inr w => if h : (Sum.inr w : Place F) ∈ V then 1 else x ⟨w, h⟩
    have ha : ∀ v ∈ V, (a v).val = 1 := by
      intro v hv
      cases v with
      | inl _ => rfl
      | inr w => simp [a, hv]
    let b : Πʳ v, [J v, K v] :=
      ⟨fun v => (a v).val, Filter.Eventually.of_forall fun v => (a v).property⟩
    refine ⟨⟨b, fun v => (a v).property, ha⟩, ?_⟩
    funext v
    change a (.inr v.val) = x v
    simp [a, v.property]
  let e := MulEquiv.ofBijective r ⟨hi, hs⟩
  exact ⟨e.symm, fun x v => congrArg Subtype.val (congrFun (e.apply_symm_apply x) v)⟩

end DescentMeasure

open DescentMeasure

set_option maxHeartbeats 1200000 in
theorem descentMeasure : DescentMeasureStatement := by
  intro hcount hprod hquot hvol F _ _ V hV
  refine ⟨outsideEquiv V hV, ?_⟩
  intro Q₁ Q₂ Q _ _ _ _ _ _ I _ _ q₁ q₂ q₃ hN
  have compare {J : Place F → Type} [∀ v, CommGroup (J v)] (K : ∀ v, Subgroup (J v))
      {E : Type} [CommGroup E] (g : (Πʳ v, [J v, K v]) →* E)
      (h : Diagram V q₁ q₂ q₃ K g) :
      Nonempty ((Q ⧸ imageGroup q₁ q₂ q₃) ≃* (E ⧸ (integralSubgroup K V).map g)) := by
    obtain ⟨H, _, ι, c, r, hi, hki, hc, hkc, hr, hcomm⟩ := h
    obtain ⟨e, he⟩ := outsideEquiv V hV J K
    let L := integralSubgroup K V
    have hq := hcount Q₁ Q Q₂ H E L q₁.toMonoidHom q₂.toMonoidHom ι c
      (Outside V) I (fun v => K (.inr v.val)) q₃.toMonoidHom r e.toMonoidHom
      (g.comp L.subtype) hi hki hc hkc hr e.surjective
      (fun z => hcomm z _ (he (fun v => r v (z v)))) hN
    obtain ⟨b, _⟩ := hq.2.2.1
    have hrange : (g.comp L.subtype).range = L.map g := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact ⟨b.trans (QuotientGroup.quotientMulEquivOfEq hrange)⟩
  refine ⟨compare, ?_⟩
  intro Ω _ _ C _ _ d τI τG hτ hreal
  obtain ⟨J, _, _, _, _, _, _, K, m, _, _, _, _, μ, _, E, _, _, _, _, _, _, ν, _, _,
    g, _, D, W, hW, hpoint, hunit, hbase, hg, hmeas, hdom, hpush, hdiag, hfib⟩ := hreal
  let L := integralSubgroup K V
  obtain ⟨e⟩ := compare K g hdiag
  have hcard : Nat.card (Q ⧸ imageGroup q₁ q₂ q₃) = (L.map g).index :=
    Nat.card_congr e.toEquiv
  have : (L.map g).FiniteIndex :=
    ⟨hcard ▸ (imageGroup q₁ q₂ q₃).index_ne_zero_of_finite⟩
  have : g.range.FiniteIndex := Subgroup.finiteIndex_of_le (L.map_le_range g)
  obtain ⟨_, hcompact, hopen, _, hnorm⟩ :=
    hprod (Place F) J C K m μ W hpoint hunit hbase V hW
  have him : MeasurableSet (L.map g : Set E) := (hcompact.image hg).measurableSet
  have hint := (hquot _ E g μ ν D hg.measurable hmeas hdom hpush).2.2 L
    hopen.measurableSet hcompact.measure_lt_top.ne him
  obtain ⟨A₀, _, f, π, hex, hπ, heq, htotal⟩ := hfib
  let W₀ := {x : Ω // π x = 1}
  have : Nonempty W₀ := by
    obtain ⟨x, hx⟩ := hπ 1
    exact ⟨x, hx⟩
  exact (hvol A₀ _ E f g L μ ν Ω W₀ π V (fun v => C v)
    (Q ⧸ imageGroup q₁ q₂ q₃) d τI τG hex heq inferInstance him hcard hint hnorm hτ htotal).2.2

end Langlands.Stabilization.Descent
