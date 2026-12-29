import Langlands.Endoscopy.Weighted.DegreeFibreDecomposition
import Langlands.Endoscopy.Weighted.WeightedPointFibres

/-! # The mass of an individual height in a degree restriction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DegreeFibre.Restriction
open _root_.CategoryTheory Langlands.GroupoidCardinality Langlands.Ngo.Nonstandard
open PointFibres TwistAverage
open private Langlands.Endoscopy.Weighted.DegreeFibre.Restriction.same_height
  Langlands.Endoscopy.Weighted.DegreeFibre.Restriction.lift from
  Langlands.Endoscopy.Weighted.DegreeFibreDecomposition
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {P K M N I J Λ : Type*} [Group P] [Group K] [AddCommGroup Λ]
    [MulAction P M] [MulAction K N]
    {ι : K →* P} {d : P →* Multiplicative Λ} {j : N → M} {t : M → Λ}
    (h : Restriction ι d j t) (p : Weight (ActionCategory P M) I) (R : I → Λ → Prop)
    (cut : ∀ m, m ∈ Set.range j ↔ R (p.val (ActionCategory.objEquiv P M m)) (t m))
    (e : {z : I × Λ // R z.1 z.2} ≃ J)

/-- The original label and height of a point of the restricted action,
expressed in any chosen indexing of the admissible pairs. -/
def levels : Weight (ActionCategory K N) J where
  val x := e ⟨(p.val (h.forget.obj x), t (j x.back)), (cut _).mp ⟨x.back, rfl⟩⟩
  invariant f := congrArg e (Subtype.ext (Prod.ext (p.invariant (h.forget.map f)) (h.same_height f)))

variable (z : {z : I × Λ // R z.1 z.2})

theorem levels_eq (x : ActionCategory K N) :
    (h.levels p R cut e).val x = e z ↔
      p.val (h.forget.obj x) = z.val.1 ∧ t (j x.back) = z.val.2 := by
  exact e.apply_eq_iff_eq.trans (Subtype.ext_iff.trans Prod.ext_iff)

private abbrev source := (fibre (h.levels p R cut e) (e z)).FullSubcategory
private abbrev target := (fibre p z.val.1).FullSubcategory

private theorem coords (x : h.source p R cut e z) :
    p.val (h.forget.obj x.obj) = z.val.1 ∧ t (j x.obj.back) = z.val.2 :=
  (h.levels_eq p R cut e z x.obj).mp x.property

/-- Forgetting a fixed height gives a functor to the old fibre. -/
private def onLevel : h.source p R cut e z ⥤ target p R z :=
  (fibre p z.val.1).lift ((fibre (h.levels p R cut e) (e z)).ι ⋙ h.forget)
    (fun x => (h.coords p R cut e z x).1)

private theorem faithful_level : (h.onLevel p R cut e z).Faithful := by
  constructor
  intro x y f g he
  have hf : h.forget.map f.hom = h.forget.map g.hom := congrArg (fun a => a.hom) he
  apply ObjectProperty.hom_ext
  exact Functor.Elements.hom_ext (h.mono (congrArg (fun a => a.hom) hf))

private theorem full_level : (h.onLevel p R cut e z).Full := by
  constructor
  intro x y f
  have ht := (h.coords p R cut e z x).2.trans (h.coords p R cut e z y).2.symm
  obtain ⟨g,hg⟩ := h.lift (x := x.obj) (y := y.obj) ht f.hom
  exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩

private theorem ess_level : (h.onLevel p R cut e z).EssSurj := by
  constructor
  intro y
  let x := y.obj
  obtain ⟨g,hg⟩ := h.onto (Multiplicative.ofAdd (z.val.2 - t x.back))
  let m := g • x.back
  have ht : t m = z.val.2 := by
    change t (g • x.back) = _
    rw [h.height, hg]
    simp
  let f : ActionCategory.objEquiv P M m ⟶ x := ⟨g⁻¹, inv_smul_smul g x.back⟩
  have hi : p.val (ActionCategory.objEquiv P M m) = z.val.1 :=
    (p.invariant f).trans y.property
  obtain ⟨u,hu⟩ := (cut m).mpr (by rw [hi,ht]; exact z.property)
  let v := ActionCategory.objEquiv K N u
  have hm : h.forget.obj v = ActionCategory.objEquiv P M m := congrArg (ActionCategory.objEquiv P M) hu
  have hv : (h.levels p R cut e).val v = e z := by
    rw [h.levels_eq, hm]
    exact ⟨hi, (congrArg t hu).trans ht⟩
  exact ⟨⟨v,hv⟩, ⟨(fibre p z.val.1).isoMk (eqToIso hm ≪≫ asIso f)⟩⟩

/-- Every surviving height over a given label keeps the original fibre groupoid. -/
def levelEquivalence : (fibre (h.levels p R cut e) (e z)).FullSubcategory ≌
    (fibre p z.val.1).FullSubcategory := by
  have : (h.onLevel p R cut e z).IsEquivalence :=
    ⟨h.faithful_level p R cut e z, h.full_level p R cut e z, h.ess_level p R cut e z⟩
  exact (h.onLevel p R cut e z).asEquivalence

/-- Only the indicated original fibre needs to be finite. -/
theorem level_mass (hf : IsFinite (ActionCategory K N))
    (hf' : IsFinite (fibre p z.val.1).FullSubcategory) :
    weightedCard hf (indicator (h.levels p R cut e) (e z)) = stableCard hf' := by
  rw [← fibre_card]
  exact weightedCard_pullback (h.levelEquivalence p R cut e z) hf' ⟨fun _ => (1 : ℂ), fun _ => rfl⟩

end Langlands.Endoscopy.Weighted.DegreeFibre.Restriction
