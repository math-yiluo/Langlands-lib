import Langlands.Endoscopy.CoTempered.RationalParabolics
import Langlands.Endoscopy.CoTempered.ClassicalNormalizedComparison

/-! # Changing the concrete group in a rational realization -/

noncomputable section
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered
open Aubert.General
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {E : Type u} [Field E] [TopologicalSpace E]
    [Algebra F E] {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : H ≃ₜ* G) {P : Subgroup H} {Q : Subgroup G}

namespace RationalRealization

/-- Use the same connected group scheme and chart, in new coordinates on its points. -/
def changeGroup (D : RationalRealization F G) : RationalRealization F H where
  chart := D.chart
  equiv := D.equiv.trans e.symm

theorem mem_changeGroup_parabolics (D : RationalRealization F G) (P : Subgroup H) :
    P ∈ (D.changeGroup e).parabolics ↔ P.comap e.symm.toMonoidHom ∈ D.parabolics := Iff.rfl

end RationalRealization

namespace ClassicalLevi
variable (hPQ : ∀ x, x ∈ P ↔ e x ∈ Q)

include hPQ in
private theorem decomp_changeGroup {M U : Subgroup G} (h : IsSemidirectDecomposition Q M U) :
    IsSemidirectDecomposition P (M.comap e.toMonoidHom) (U.comap e.toMonoidHom) := by
  refine ⟨fun x hx => (hPQ x).mpr (h.levi_le hx),
    fun x hx => (hPQ x).mpr (h.unipotent_le hx), ?_, ?_⟩
  · exact le_trans (fun x hx => h.le_normalizer ((hPQ x).mp hx))
      (Subgroup.le_normalizer_comap e.toMonoidHom)
  · exact isComplement'_comap_equiv (GroupTransport.subgroupEquiv e hPQ).toMulEquiv
      h.isComplement'

/-- Transport the Levi and radical by inverse image and keep the given product coordinates. -/
def changeGroup (L : ClassicalLevi E Q) (hPQ : ∀ x, x ∈ P ↔ e x ∈ Q) : ClassicalLevi E P where
  M := L.M.comap e.toMonoidHom
  U := L.U.comap e.toMonoidHom
  decomp := decomp_changeGroup e hPQ L.decomp
  closed := L.closed.preimage e.continuous
  k := L.k
  pos := L.pos
  H := L.H
  equiv := (GroupTransport.subgroupEquiv e (fun _ => Iff.rfl)).trans L.equiv

namespace RationalData
variable {D : RationalRealization F G} {L : ClassicalLevi E Q}

/-- Retain all scheme morphisms, the lattice element and the standard face.
Only the point coordinates change. -/
def changeGroup (R : L.RationalData D) (hPQ : ∀ x, x ∈ P ↔ e x ∈ Q) :
    (L.changeGroup e hPQ).RationalData (D.changeGroup e) where
  Q := R.Q
  M := R.M
  U := R.U
  A := R.A
  p := R.p
  l := R.l
  r := R.r
  a := R.a
  hp := R.hp
  hl := R.hl
  hr := R.hr
  hmul := R.hmul
  ha := R.ha
  pointP y := by
    change _ ↔ e.symm (D.equiv y) ∈ P
    rw [hPQ, e.apply_symm_apply]
    exact R.pointP y
  pointM y := by
    change _ ↔ e (e.symm (D.equiv y)) ∈ L.M
    rw [e.apply_symm_apply]
    exact R.pointM y
  pointU y := by
    change _ ↔ e (e.symm (D.equiv y)) ∈ L.U
    rw [e.apply_symm_apply]
    exact R.pointU y
  c := R.c
  scalar t := by
    refine Eq.trans ?_ (R.scalar t)
    apply congrArg L.equiv
    apply Subtype.ext
    exact e.apply_symm_apply _
  orientation := R.orientation
  J := R.J
  maximal := R.maximal
  x := R.x
  standardP y := by
    change _ ↔ e.symm (D.conjugated R.x y) ∈ P
    rw [hPQ, e.apply_symm_apply]
    exact R.standardP y
  standardM y := by
    change _ ↔ e (e.symm (D.conjugated R.x y)) ∈ L.M
    rw [e.apply_symm_apply]
    exact R.standardM y
  standardU y := by
    change _ ↔ e (e.symm (D.conjugated R.x y)) ∈ L.U
    rw [e.apply_symm_apply]
    exact R.standardU y
end RationalData
end ClassicalLevi

namespace ClassicalParabolics
variable (C : ClassicalParabolics E G)

private theorem mem_image (P : Subgroup H) (x : H) :
    x ∈ P ↔ e x ∈ P.comap e.symm.toMonoidHom := by
  change _ ↔ e.symm (e x) ∈ P
  rw [e.symm_apply_apply]

private theorem maximal_changeGroup (P : Subgroup H)
    (hp : Maximal (fun S => S.comap e.symm.toMonoidHom ∈ C.parabolic ∧ S ≠ ⊤) P) :
    Maximal (fun S => S ∈ C.parabolic ∧ S ≠ ⊤) (P.comap e.symm.toMonoidHom) := by
  refine ⟨⟨hp.1.1, fun h => hp.1.2 (top_unique fun x _ => (mem_image e P x).mpr
    (by rw [h]; trivial))⟩, ?_⟩
  intro S hS hPS
  have he : (S.comap e.toMonoidHom).comap e.symm.toMonoidHom = S := by
    ext x
    change e (e.symm x) ∈ S ↔ _
    rw [e.apply_symm_apply]
  have hle : S.comap e.toMonoidHom ≤ P := by
    apply hp.2
    · refine ⟨by rw [he]; exact hS.1, fun h => hS.2 ?_⟩
      rw [← he, h, Subgroup.comap_top]
    · exact fun x hx => hPS ((mem_image e P x).mp hx)
  exact he ▸ Subgroup.comap_mono (f := e.symm.toMonoidHom) hle

/-- The entire system in the new point coordinates, with the transported maximal Levis. -/
def changeGroup : ClassicalParabolics E H where
  parabolic := {P | P.comap e.symm.toMonoidHom ∈ C.parabolic}
  levi P h := (C.levi _ (maximal_changeGroup e C P h)).changeGroup e (mem_image e P)

variable {C} in
/-- The rational realization in the new coordinates applies at every maximal proper member. -/
def RationalRealization.changeGroup (D : C.RationalRealization F) :
    (C.changeGroup e).RationalRealization F where
  toRationalRealization := D.toRationalRealization.changeGroup e
  data P h := (D.data _ (maximal_changeGroup e C P h)).changeGroup e (mem_image e P)

end ClassicalParabolics
end Langlands.Endoscopy.CoTempered
