import Langlands.Endoscopy.CoTempered.ComponentCommonCell
import Langlands.Representation.Aubert.General.SemidirectQuotientCompactness

/-! # Subgroup criteria for a stable refinement -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction Geometric
universe g i l

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} (C : IndexTwo.TerminalData D ι) (s : Finset ι)
    (Q : Subgroup H) (w : H)

/-- The intersection of the conjugated target radical with the inducing
subgroup, in the original coordinates of the inducing subgroup. -/
def sourceIntersection : Subgroup Q :=
  (C.U s).comap ((MulAut.conj w).toMonoidHom.comp Q.subtype)

namespace StableCell
variable {C s Q w} (c : StableCell C s Q w) {L : Type l} [Group L] (p : Q →* L)

/-- The projected radical in the compact comparison is the image of the
ordinary subgroup intersection on the source side. -/
theorem radicalMap_range : (c.radicalMap p).range = (sourceIntersection C s Q w).map p := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    let a := c.diagram.onIntersection x
    refine ⟨stabilizerToInducing Q (C.P s) w a, ?_, rfl⟩
    change MulAut.conj w (MulAut.conj w⁻¹ a.val.val) ∈ C.U s
    have h : (C.dec s).projection a.val = 1 :=
      congrArg Subtype.val (show c.diagram.projection x.val.val = 1 from x.val.property)
    rw [map_inv, MulAut.apply_inv_self]
    exact ((C.dec s).projection_eq_one_iff a.val).mp h
  · rintro ⟨q, hq, rfl⟩
    have h : MulAut.conj w q.val ∈ C.U s := hq
    let x : C.P s := ⟨MulAut.conj w q.val, (C.dec s).unipotent_le h⟩
    have hx : MulAut.conj w⁻¹ x.val = q.val := by
      change MulAut.conj w⁻¹ (MulAut.conj w q.val) = _
      rw [map_inv, MulAut.inv_apply_self]
    have hx' : x ∈ c.diagram.H := by
      change MulAut.conj w⁻¹ x.val ∈ Q
      exact hx ▸ q.property
    let z : c.diagram.P := ⟨x, c.diagram.hHP hx'⟩
    have hz : z ∈ c.diagram.N := Subtype.ext (((C.dec s).projection_eq_one_iff x).mpr h)
    let b : c.diagram.I := ⟨⟨z, hz⟩, hx'⟩
    exact ⟨b, congrArg p (show stabilizerToInducing Q (C.P s) w
      (c.diagram.onIntersection b) = q from Subtype.ext hx)⟩

/-- A split source projection reduces the radical image to an intersection
in its Levi. The preservation condition is on the original intersection. -/
theorem radicalMap_range_of_section (j : L →* Q) (hj : ∀ l, p (j l) = l)
    (hp : ∀ q ∈ sourceIntersection C s Q w, j (p q) ∈ sourceIntersection C s Q w) :
    (c.radicalMap p).range = (sourceIntersection C s Q w).comap j := by
  rw [c.radicalMap_range p]
  ext l
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hp q hq
  · exact fun h => ⟨j l, h, hj l⟩
end StableCell

namespace CellData
variable {L : Type l} [Group L] (X : CellData H L)

/-- Tests using only the ambient subgroups of the target. -/
structure Refines : Prop where
  le : X.R ≤ C.P s
  radical : C.U s ≤ X.R
  levi : X.R.subgroupOf (C.M s) = orbitStabilizer Q (C.M s) X.w
  stabilizer : orbitStabilizer Q (C.P s) X.w ≤ X.R.subgroupOf (C.P s)

open scoped Pointwise in
/-- The product formula for a refinement and preservation of the
stabilizer by Levi projection imply the ambient subgroup tests. -/
theorem refines_of_product
    (hR : (X.R : Set H) =
      ((C.M s ⊓ Q.comap (MulAut.conj X.w⁻¹).toMonoidHom : Subgroup H) : Set H) *
      (C.U s : Set H))
    (hπ : ∀ x : orbitStabilizer Q (C.P s) X.w,
      (C.dec s).projection x.val ∈ orbitStabilizer Q (C.M s) X.w) :
    Refines C s Q X := by
  have hm (x : C.M s) (hx : x ∈ orbitStabilizer Q (C.M s) X.w) : x.val ∈ X.R := by
    change x.val ∈ (X.R : Set H)
    rw [hR]
    exact ⟨x.val, ⟨x.property, hx⟩, 1, (C.U s).one_mem, mul_one _⟩
  have hu : C.U s ≤ X.R := by
    intro x hx
    change x ∈ (X.R : Set H)
    rw [hR]
    exact ⟨1, Subgroup.one_mem _, x, hx, one_mul _⟩
  refine ⟨?_, hu, ?_, ?_⟩
  · intro x hx
    change x ∈ (X.R : Set H) at hx
    rw [hR] at hx
    obtain ⟨m, h, u, h', rfl⟩ := hx
    exact (C.P s).mul_mem ((C.dec s).levi_le h.1) ((C.dec s).unipotent_le h')
  · apply le_antisymm _ (fun {x} hx => hm x hx)
    intro x hx
    change x.val ∈ (X.R : Set H) at hx
    rw [hR] at hx
    obtain ⟨m, h, u, h', he⟩ := hx
    have heq : (⟨m, h.1⟩ : C.M s) = x := by
      let a := Subgroup.inclusion (C.dec s).levi_le
      let b := Subgroup.inclusion (C.dec s).unipotent_le
      have e : a ⟨m, h.1⟩ * b ⟨u, h'⟩ = a x := Subtype.ext he
      have h₀ := congrArg (C.dec s).projection e
      have ha (z : C.M s) : (C.dec s).projection (a z) = z := (C.dec s).projection_levi z
      have hb (z : C.U s) : (C.dec s).projection (b z) = 1 := (C.dec s).projection_unipotent z
      rw [map_mul, ha, hb, mul_one, ha] at h₀
      exact h₀
    rw [← heq]
    exact h.2
  · intro x hx
    have h := X.R.mul_mem (hm _ (hπ ⟨x, hx⟩)) (hu ((C.dec s).projection_inv_mul_mem x))
    change x.val ∈ X.R
    simpa only [mul_inv_cancel_left] using h

variable {X C s Q} (h : Refines C s Q X)
include h

theorem Refines.mem (x : C.P s) :
    x.val ∈ X.R ↔ (C.dec s).projection x ∈ orbitStabilizer Q (C.M s) X.w := by
  rw [← h.levi]
  let m := ((C.dec s).projection x).val
  change x.val ∈ X.R ↔ m ∈ X.R
  have hu : m⁻¹ * x.val ∈ X.R := h.radical ((C.dec s).projection_inv_mul_mem x)
  constructor
  · intro hx
    simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using X.R.mul_mem hx (X.R.inv_mem hu)
  · intro hm
    simpa only [mul_inv_cancel_left] using X.R.mul_mem hm hu

theorem Refines.compact [CompactSpace (LeftQuotient X.R)]
    (hc : IsClosed (C.P s : Set H)) (hp : Continuous (C.dec s).projection) :
    CompactSpace (LeftQuotient (orbitStabilizer Q (C.M s) X.w)) := by
  rw [← h.levi]
  exact (C.dec s).compactSpace_leftQuotient_subgroupOf_levi hc hp h.le h.radical

/-- Construct a stable cell from an invariant inverse left coset. -/
def Refines.cell (hs : s.map C.action.a.toEmbedding = s)
    (hQ : ∀ x, C.action.θ x ∈ Q ↔ x ∈ Q) (hcQ : IsClosed (Q : Set H))
    (hc : IsClosed (C.P s : Set H)) (hp : Continuous (C.dec s).projection)
    (y : Q) (hy : C.action.θ X.w⁻¹ = y.val * X.w⁻¹) : StableCell C s Q X.w where
  hs := hs
  hQ := hQ
  hcQ := hcQ
  hcP := hc
  hc := hp
  proj x := (h.mem x.val).mp (h.stabilizer x.property)
  y := y
  hy := hy
end CellData
end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
