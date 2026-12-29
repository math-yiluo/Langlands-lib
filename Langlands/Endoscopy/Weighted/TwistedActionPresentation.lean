import Langlands.Ngo.Counting.TwistedPoint

/-! # Frobenius twists of a presentation by an action groupoid -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory Langlands.Ngo.Counting
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {P Q M N : Type*} [Group P] [Group Q] [MulAction P M] [MulAction Q N]
    (μ : P →* Q) (f : M → N)

/-- An equivariant family meeting all orbits and inducing bijections of transporters. -/
structure ActionPresentation : Prop where
  act : ∀ g x, f (g • x) = μ g • f x
  cover : ∀ y, ∃ (x : M) (a : Q), a • f x = y
  lift : ∀ x y (a : Q), a • f x = f y → ∃! g, μ g = a ∧ g • x = y

namespace ActionPresentation
variable {μ f} (h : ActionPresentation μ f)

/-- Extend arrows and map the objects of the presenting action. -/
def functor : ActionCategory P M ⥤ ActionCategory Q N where
  obj x := ActionCategory.objEquiv Q N (f x.back)
  map {x y} a := ⟨μ a.hom, by
    change μ a.hom • f x.back = f y.back
    rw [← h.act, show (a.hom : P) • x.back = y.back from a.map_val]⟩
  map_id _ := Functor.Elements.hom_ext (map_one μ)
  map_comp a b := Functor.Elements.hom_ext (map_mul μ b.hom a.hom)

include h in
theorem unique {g g' : P} {x : M} (hg : μ g = μ g') (hx : g • x = g' • x) : g = g' :=
  (h.lift x (g' • x) (μ g') (h.act g' x).symm).unique ⟨hg,hx⟩ ⟨rfl,rfl⟩

private theorem faithful : h.functor.Faithful := by
  constructor
  intro x y a b hab
  have ha : (a.hom : P) • x.back = y.back := a.map_val
  have hb : (b.hom : P) • x.back = y.back := b.map_val
  exact Functor.Elements.hom_ext (h.unique (congrArg (fun z => z.hom) hab) (ha.trans hb.symm))

private theorem full : h.functor.Full := by
  constructor
  intro x y a
  obtain ⟨g,⟨hg,hx⟩,_⟩ := h.lift x.back y.back a.hom a.map_val
  exact ⟨⟨g,hx⟩, Functor.Elements.hom_ext hg⟩

private theorem ess : h.functor.EssSurj := by
  constructor
  intro y
  obtain ⟨x,a,ha⟩ := h.cover y.back
  let X := ActionCategory.objEquiv P M x
  let u : h.functor.obj X ⟶ y := ⟨a,ha⟩
  exact ⟨X, ⟨asIso u⟩⟩

/-- The groupoid presented by the equivariant family. -/
def equivalence : ActionCategory P M ≌ ActionCategory Q N := by
  have : h.functor.IsEquivalence := ⟨h.faithful, h.full, h.ess⟩
  exact h.functor.asEquivalence

variable {σ : P ≃* P} {τ : M ≃ M} {σ' : Q ≃* Q} {τ' : N ≃ N}
  (a : ∀ g x, τ (g • x) = σ g • τ x) (b : ∀ g y, τ' (g • y) = σ' g • τ' y)
  (hσ : ∀ g, μ (σ g) = σ' (μ g)) (hτ : ∀ x, f (τ x) = τ' (f x))

/-- Apply the family and the group homomorphism to the two coordinates. -/
def project (x : TwistedPoint σ τ a) : TwistedPoint σ' τ' b :=
  ⟨f x.point, μ x.twist, by rw [← hτ, ← h.act, x.fixed]⟩

include hσ in
theorem project_smul (g : P) (x : TwistedPoint σ τ a) :
    h.project a b hτ (g • x) = μ g • h.project a b hτ x := by
  refine TwistedPoint.ext (h.act g x.point) ?_
  change μ (g * x.twist * (σ g)⁻¹) = μ g * μ x.twist * (σ' (μ g))⁻¹
  rw [map_mul, map_mul, map_inv, hσ]

include hσ in
/-- The presentation persists after adjoining an arrow from the Frobenius translate. -/
theorem twisted : ActionPresentation μ (h.project a b hτ) where
  act := h.project_smul a b hσ hτ
  cover y := by
    obtain ⟨m,u,hu⟩ := h.cover y.point
    let z := u⁻¹ • y
    have hm : f m = z.point := by
      change f m = u⁻¹ • y.point
      rw [← hu, inv_smul_smul]
    obtain ⟨g,⟨hg,hfix⟩,_⟩ := h.lift (τ m) m z.twist (by rw [hτ, hm, z.fixed])
    let x : TwistedPoint σ τ a := ⟨m,g,hfix⟩
    have he : h.project a b hτ x = z := TwistedPoint.ext hm hg
    exact ⟨x,u,by rw [he]; exact smul_inv_smul u y⟩
  lift x y u hu := by
    obtain ⟨g,⟨hg,hx⟩,_⟩ := h.lift x.point y.point u (congrArg TwistedPoint.point hu)
    have he : h.project a b hτ (g • x) = h.project a b hτ y := by
      rw [h.project_smul a b hσ hτ, hg, hu]
    have hp : (g • x).point = y.point := hx
    have ht : (g • x).twist = y.twist := by
      apply h.unique (x := τ y.point) (congrArg TwistedPoint.twist he)
      rw [y.fixed, ← hp, (g • x).fixed]
    have hxy := TwistedPoint.ext hp ht
    refine ⟨g, ⟨hg,hxy⟩, ?_⟩
    rintro g' ⟨hg',hx'⟩
    exact h.unique (x := x.point) (hg'.trans hg.symm)
      (congrArg TwistedPoint.point (hx'.trans hxy.symm))

/-- Equivalence on twists with the original map on the twisting elements. -/
def twistEquivalence : TwistedGroupoid σ τ a ≌ TwistedGroupoid σ' τ' b :=
  (h.twisted a b hσ hτ).equivalence

theorem twistEquivalence_obj (x : TwistedGroupoid σ τ a) :
    ((h.twistEquivalence a b hσ hτ).functor.obj x).back = h.project a b hτ x.back := rfl

theorem twistEquivalence_map {x y : TwistedGroupoid σ τ a} (v : x ⟶ y) :
    ((h.twistEquivalence a b hσ hτ).functor.map v).hom = μ v.hom := rfl

end ActionPresentation
end Langlands.Endoscopy.Weighted
