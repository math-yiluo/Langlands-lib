import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! # Invariant measures in triangular coordinates with a central additive factor -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory MeasureTheory.Measure Set

namespace Langlands.Global.WeilSiegel

variable {N L P S : Type*} [Group N] [Group L] [AddCommGroup P] [AddCommGroup S]
    [MeasurableSpace N] [MeasurableSpace L] [MeasurableSpace P] [MeasurableSpace S]
    (e : N ≃ᵐ (L × P × S)) (A : L → P → P)

/-- The first component multiplies, the second transforms affinely, and the
last adds up to a correction independent of the two last coordinates. -/
structure IsTriangularGroupChart : Prop where
  line : ∀ g h, (e (g*h)).1 = (e g).1 * (e h).1
  shift : ∀ g h, (e (g*h)).2.1 = (e g).2.1 + A (e g).1 (e h).2.1
  central : ∃ C : L → P → L → P → S, ∀ g h,
    (e (g*h)).2.2 = (e g).2.2 + (e h).2.2 + C (e g).1 (e g).2.1 (e h).1 (e h).2.1

/-- Product measure in the chart. -/
def triangularGroupMeasure (μ : Measure L) (ν : Measure P) (ξ : Measure S) : Measure N :=
  (μ.prod (ν.prod ξ)).map e.symm

variable (μ : Measure L) (ν : Measure P) (ξ : Measure S)
local notation "κ" => triangularGroupMeasure e μ ν ξ

omit [Group N] [Group L] [AddCommGroup P] [AddCommGroup S] in
theorem triangularGroupMeasure_box [SFinite ν] [SFinite ξ] (U : Set L) (V : Set P) (W : Set S) :
    κ (e ⁻¹' (U ×ˢ V ×ˢ W)) = μ U * (ν V * ξ W) := by
  rw [triangularGroupMeasure, e.symm.map_apply, preimage_preimage]
  simp [prod_prod]

section Invariance
variable [SFinite μ] [SFinite ν] [SFinite ξ]

omit [Group N] [Group L] [AddCommGroup P] [AddCommGroup S] in
private theorem map_triangularGroupMeasure {f : N → N} (hf : Measurable f)
    (r : L → L) (t : L → P → P) (d : L → P → S → S)
    (he : ∀ g, e (f g) = (r (e g).1, t (e g).1 (e g).2.1, d (e g).1 (e g).2.1 (e g).2.2))
    (hr : MeasurePreserving r μ μ) (ht : ∀ l, MeasurePreserving (t l) ν ν)
    (hd : ∀ l p, MeasurePreserving (d l p) ξ ξ) : (κ).map f = κ := by
  let F := fun l (w : P × S) => (t l w.1, d l w.1 w.2)
  have heq : e ∘ f ∘ e.symm = fun z : L × P × S => (r z.1,F z.1 z.2) := by
    funext z
    simp [he,F]
  have hm : Measurable (fun z : L × P × S => (r z.1,F z.1 z.2)) :=
    heq ▸ e.measurable.comp (hf.comp e.symm.measurable)
  have hF : ∀ l, MeasurePreserving (F l) (ν.prod ξ) (ν.prod ξ) := by
    intro l
    have hm' : Measurable (F l) := hm.snd.comp (measurable_const.prodMk measurable_id)
    exact (ht l).skew_product (g := d l) hm'.snd
      (Filter.Eventually.of_forall fun p => (hd l p).map_eq)
  apply e.map_measurableEquiv_injective
  rw [triangularGroupMeasure, map_map hf e.symm.measurable,
    map_map e.measurable (hf.comp e.symm.measurable),heq,e.map_map_symm]
  exact (hr.skew_product (g := F) hm.snd (Filter.Eventually.of_forall fun l => (hF l).map_eq)).map_eq

variable [MeasurableMul N] [MeasurableMul L] [MeasurableAdd P] [MeasurableAdd S]
    [ν.IsAddLeftInvariant] [ξ.IsAddLeftInvariant]

/-- Left translation preserves the product if the linear part of each affine
map preserves the second measure. -/
theorem IsTriangularGroupChart.leftInvariant (h : IsTriangularGroupChart e A)
    [μ.IsMulLeftInvariant] (hA : ∀ l, MeasurePreserving (A l) ν ν) :
    (κ).IsMulLeftInvariant := by
  obtain ⟨C,hC⟩ := h.central
  constructor
  intro g
  refine map_triangularGroupMeasure e μ ν ξ (measurable_const_mul g) ((e g).1 * ·)
    (fun _ p => (e g).2.1 + A (e g).1 p)
    (fun l p s => (e g).2.2 + s + C (e g).1 (e g).2.1 l p)
    (fun y => Prod.ext (h.line g y) (Prod.ext (h.shift g y) (hC g y)))
    (measurePreserving_mul_left μ _) (fun _ => (hA _).add_left ν _) ?_
  exact fun _ _ => (measurePreserving_add_left ξ _).add_right ξ _

/-- Right translation only translates the two additive coordinates in sequence. -/
theorem IsTriangularGroupChart.rightInvariant (h : IsTriangularGroupChart e A)
    [μ.IsMulRightInvariant] : (κ).IsMulRightInvariant := by
  obtain ⟨C,hC⟩ := h.central
  constructor
  intro g
  refine map_triangularGroupMeasure e μ ν ξ (measurable_mul_const g) (· * (e g).1)
    (fun l p => p + A l (e g).2.1)
    (fun l p s => s + (e g).2.2 + C l p (e g).1 (e g).2.1)
    (fun y => Prod.ext (h.line y g) (Prod.ext (h.shift y g) (hC y g)))
    (measurePreserving_mul_right μ _) (fun _ => measurePreserving_add_right ν _) ?_
  exact fun _ _ => (measurePreserving_add_right ξ _).add_right ξ _

end Invariance

/-- If subgroup membership is coordinatewise, a product of three exact
transversals pulls back to a fundamental domain of the same product mass. -/
theorem IsTriangularGroupChart.fundamentalDomain [SFinite ν] [SFinite ξ]
    (h : IsTriangularGroupChart e A) (Γ : Subgroup N) (Δ : Subgroup L)
    (Λ : AddSubgroup P) (Ω : AddSubgroup S)
    (hΓ : ∀ g, g ∈ Γ ↔ (e g).1 ∈ Δ ∧ (e g).2.1 ∈ Λ ∧ (e g).2.2 ∈ Ω)
    {U : Set L} {V : Set P} {W : Set S}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hW : MeasurableSet W)
    (hu : ∀ x : L, ∃! l : Δ, (l:L) * x ∈ U)
    (hv : ∀ y : P, ∃! p : Λ, (p:P) + y ∈ V)
    (hw : ∀ z : S, ∃! s : Ω, (s:S) + z ∈ W) :
    IsFundamentalDomain Γ (e ⁻¹' (U ×ˢ V ×ˢ W)) κ ∧
      κ (e ⁻¹' (U ×ˢ V ×ˢ W)) = μ U * (ν V * ξ W) := by
  refine ⟨IsFundamentalDomain.mk' ((hU.prod (hV.prod hW)).preimage e.measurable).nullMeasurableSet ?_,
    triangularGroupMeasure_box e μ ν ξ U V W⟩
  obtain ⟨C,hC⟩ := h.central
  intro x
  obtain ⟨l,hl,hlu⟩ := hu (e x).1
  obtain ⟨p,hp,hpu⟩ := hv (A l.val (e x).2.1)
  obtain ⟨s,hs,hsu⟩ := hw ((e x).2.2 + C l.val p.val (e x).1 (e x).2.1)
  let g := e.symm (l.val,p.val,s.val)
  have eg : e g = (l.val,p.val,s.val) := e.apply_symm_apply _
  have hg : g ∈ Γ := (hΓ g).mpr (by rw [eg]; exact ⟨l.property,p.property,s.property⟩)
  have test (b : Γ) : b • x ∈ e ⁻¹' (U ×ˢ V ×ˢ W) ↔
      (e b.val).1 * (e x).1 ∈ U ∧ (e b.val).2.1 + A (e b.val).1 (e x).2.1 ∈ V ∧
      (e b.val).2.2 + ((e x).2.2 + C (e b.val).1 (e b.val).2.1 (e x).1 (e x).2.1) ∈ W := by
    change e (b.val * x) ∈ U ×ˢ V ×ˢ W ↔ _
    rw [mem_prod,mem_prod,h.line,h.shift,hC,add_assoc]
  refine ⟨⟨g,hg⟩,(test _).mpr (by rw [eg]; exact ⟨hl,hp,hs⟩),?_⟩
  intro b hb
  obtain ⟨b₁,b₂,b₃⟩ := (hΓ _).mp b.property
  obtain ⟨h₁,h₂,h₃⟩ := (test b).mp hb
  have e₁ : (e b.val).1 = l.val := congrArg Subtype.val (hlu ⟨_,b₁⟩ h₁)
  rw [e₁] at h₂ h₃
  have e₂ : (e b.val).2.1 = p.val := congrArg Subtype.val (hpu ⟨_,b₂⟩ h₂)
  rw [e₂] at h₃
  have e₃ : (e b.val).2.2 = s.val := congrArg Subtype.val (hsu ⟨_,b₃⟩ h₃)
  exact Subtype.ext (e.injective ((Prod.ext e₁ (Prod.ext e₂ e₃)).trans eg.symm))

variable {N' L' P' S' : Type*} [Group N'] [Group L'] [AddCommGroup P'] [AddCommGroup S']
    [MeasurableSpace N'] [MeasurableSpace L'] [MeasurableSpace P'] [MeasurableSpace S']
    (e' : N' ≃ᵐ (L' × P' × S')) (A' : L' → P' → P')

/-- Pair corresponding coordinates of two charts. -/
def triangularProductChart : (N × N') ≃ᵐ ((L × L') × (P × P') × (S × S')) where
  toFun g := (((e g.1).1,(e' g.2).1),((e g.1).2.1,(e' g.2).2.1),((e g.1).2.2,(e' g.2).2.2))
  invFun z := (e.symm (z.1.1,z.2.1.1,z.2.2.1),e'.symm (z.1.2,z.2.1.2,z.2.2.2))
  left_inv := by intro g; simp
  right_inv := by intro z; simp
  measurable_toFun := by
    have h : Measurable fun g : N × N' => e g.1 := e.measurable.comp measurable_fst
    have k : Measurable fun g : N × N' => e' g.2 := e'.measurable.comp measurable_snd
    exact (h.fst.prodMk k.fst).prodMk ((h.snd.fst.prodMk k.snd.fst).prodMk
      (h.snd.snd.prodMk k.snd.snd))
  measurable_invFun := (e.symm.measurable.comp (measurable_fst.fst.prodMk
    (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst))).prodMk
    (e'.symm.measurable.comp (measurable_fst.snd.prodMk
      (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)))

/-- The direct product has the same triangular multiplication law. -/
theorem IsTriangularGroupChart.prod (h : IsTriangularGroupChart e A)
    (h' : IsTriangularGroupChart e' A') : IsTriangularGroupChart (triangularProductChart e e')
      (fun l p => (A l.1 p.1,A' l.2 p.2)) := by
  obtain ⟨C,hC⟩ := h.central
  obtain ⟨C',hC'⟩ := h'.central
  exact ⟨fun g k => Prod.ext (h.line g.1 k.1) (h'.line g.2 k.2),
    fun g k => Prod.ext (h.shift g.1 k.1) (h'.shift g.2 k.2),
    fun l p m q => (C l.1 p.1 m.1 q.1,C' l.2 p.2 m.2 q.2),
    fun g k => Prod.ext (hC g.1 k.1) (hC' g.2 k.2)⟩

end Langlands.Global.WeilSiegel
