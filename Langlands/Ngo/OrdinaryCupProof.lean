import Langlands.Ngo.OrdinaryCup
import Langlands.Ngo.Counting.OrbitCupChangeProof

/-! # Transport of the ordinary character condition -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open AlgebraicGeometry Multiplicative
open Langlands.GroupScheme Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting
universe u i y

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.algebra OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField fieldL algebraL galoisL closedL

namespace OrdinaryPair
variable (P : OrdinaryPair.{u,i,y}) (e : P.s.L ≃ₐ[P.F] SeparableClosure P.F)
  (r : TorusH1 P.F P.s.L P.J.group ≃* TorusH1 P.F (SeparableClosure P.F) P.J.group)
  (hr : CarriesOrbitCocycles e P.J.group r)
private local instance : IsSepClosure P.F P.s.L := ⟨P.s.closedL, inferInstance⟩
local notation "Y" => torusAction P.F P.s.L P.J.group
local notation "Y'" => torusAction P.F (SeparableClosure P.F) P.J.group

private theorem cup_exists (ξ : fixedDual Y) :
    ∃ χ : TorusH1 P.F P.s.L P.J.group →* ℂˣ,
      ∀ z v, χ z = v ↔ HasTorusValue P.F P.s.L P.J.group ξ z v := by
  obtain ⟨d, hd, _⟩ := (torusDuality P.F P.s.L P.J.group P.J.torus.isTorus).1.2.2.1
  exact ⟨(torsionRestriction Y ξ).comp d.toMonoidHom, hd ξ⟩

include hr in
private theorem transfer_exists (ξ : fixedDual Y) : ∃ ξ', P.InClosure e ξ ξ' := by
  obtain ⟨χ, hχ⟩ := P.cup_exists ξ
  obtain ⟨E, _, _, _, _, _, _, hE, _⟩ := (hχ 1 (χ 1)).mp rfl
  let f := e.toAlgHom.comp (IsScalarTower.toAlgHom P.F E P.s.L)
  let : Algebra E (SeparableClosure P.F) := f.toRingHom.toAlgebra
  let : IsScalarTower P.F E (SeparableClosure P.F) := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun x => (f.commutes x).symm)
  have he : ∀ x, e (algebraMap E P.s.L x) = algebraMap E (SeparableClosure P.F) x := fun x => rfl
  obtain ⟨ξ', hξ', _⟩ := (orbitCupChange P.F E P.s.L (SeparableClosure P.F) P.J.group
    P.J.torus.isTorus hE e he r hr ξ).1
  exact ⟨ξ', E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hE, he, hξ'⟩

include hr in
private theorem transfer_value (ξ : fixedDual Y) (ξ' : fixedDual Y') (h : P.InClosure e ξ ξ') :
    ∀ z v, HasTorusValue P.F P.s.L P.J.group ξ z v ↔
      HasTorusValue P.F (SeparableClosure P.F) P.J.group ξ' (r z) v := by
  obtain ⟨E, _, _, _, _, _, _, _, _, hE, he, hξ⟩ := h
  exact (orbitCupChange P.F E P.s.L (SeparableClosure P.F) P.J.group
    P.J.torus.isTorus hE e he r hr ξ).2 ξ' hξ

end OrdinaryPair

/-- Transfer the cameral coordinates and evaluate the same cup on either side. -/
theorem ordinaryCup : OrdinaryCupStatement.{u,i,y} := by
  intro P e r hr
  refine ⟨P.transfer_exists e r hr, ?_, ?_⟩
  · intro χ
    constructor
    · rintro ⟨p, L, ξ, hξ, hχ⟩
      obtain ⟨ξ', h⟩ := P.transfer_exists e r hr ξ
      exact ⟨ξ', ⟨ξ, ⟨p, L, hξ⟩, h⟩, fun z v =>
        (hχ z v).trans (P.transfer_value e r hr ξ ξ' h z v)⟩
    · rintro ⟨ξ', ⟨ξ, ⟨p, L, hξ⟩, h⟩, hχ⟩
      exact ⟨p, L, ξ, hξ, fun z v =>
        (hχ z v).trans (P.transfer_value e r hr ξ ξ' h z v).symm⟩
  · rintro ξ' ⟨ξ, _, h⟩
    obtain ⟨χ, hχ⟩ := P.cup_exists ξ
    exact ⟨χ, fun z v => (hχ z v).trans (P.transfer_value e r hr ξ ξ' h z v)⟩

end Langlands.Ngo
