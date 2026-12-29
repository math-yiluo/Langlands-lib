import Langlands.Endoscopy.CoTempered.StarSegmentLines

/-! # The two coordinate maps for a segment endpoint -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GeneralLinear MixedProductTensor PadicField.TopologicalData
universe u r

namespace StarLinearSegment
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
  {n k l : ℕ}

/-- Ordinary block order, with the terminal block extracted. -/
def LastChart (Δ : Segment.{r,u} T) (d : n = Δ.degree) (q : ℕ)
    (hq : 0 < q) (hl : q < Δ.length)
    (e : k = (Δ.terminal q hl).degree) (j : l = (Δ.initial q hq).degree) :
    ∀ (_U M : Subgroup (GeneralLinear n F.Carrier)),
    (M →* GeneralLinear k F.Carrier × GeneralLinear l F.Carrier) → Prop := by
  subst n k l
  exact fun U M f =>
    U = (Δ.splitShape q hq hl).unipotentSubgroup F.Carrier ∧
    ∃ i : M ≤ (Δ.splitShape q hq hl).leviSubgroup F.Carrier,
      ∀ z, f z = coordinates Δ q hq hl (Subgroup.inclusion i z)

/-- Reverse block order, with field transport and inverse transpose allowed
on the extracted initial block. -/
def FirstChart (Δ : Segment.{r,u} T) (d : n = Δ.degree) (q : ℕ)
    (hq : 0 < q) (hl : q < Δ.length)
    (e : k = (Δ.initial q hq).degree) (j : l = (Δ.terminal q hl).degree) :
    letI := T.topology
    (GeneralLinear k F.Carrier ≃ₜ* GeneralLinear k F.Carrier) →
    ∀ (_U M : Subgroup (GeneralLinear n F.Carrier)),
    (M →* GeneralLinear k F.Carrier × GeneralLinear l F.Carrier) → Prop := by
  subst n k l
  let := T.topology
  exact fun a U M f =>
    U = (Δ.splitShape q hq hl).unipotentSubgroup F.Carrier ∧
    ∃ i : M ≤ (Δ.splitShape q hq hl).leviSubgroup F.Carrier,
      ∀ z, let y := coordinates Δ q hq hl (Subgroup.inclusion i z)
           f z = (a y.2,y.1)

/-- At length one the whole GL factor is extracted. -/
def PointChart (T : F.TopologicalData) (e : k = n) :
    letI := T.topology
    (GeneralLinear k F.Carrier ≃ₜ* GeneralLinear k F.Carrier) →
    ∀ (_U M : Subgroup (GeneralLinear n F.Carrier)),
    (M →* GeneralLinear k F.Carrier × GeneralLinear l F.Carrier) → Prop := by
  subst k
  let := T.topology
  exact fun a U M f => U = ⊥ ∧ ∀ z, f z = (a z.val,1)

end StarLinearSegment
open StarLinearSegment

/-- Derive the action in the endpoint diagram from coordinates of the
radical and Levi, and heads of the indicated subsegments. -/
def StarSegmentActionsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData),
    letI := T.topology
    ∀ {n m : ℕ} {S : SmoothRep.{0,u,max u r} ℂ (GeneralLinear n F.Carrier)}
      (H : Head.{u,r} T S m) {k l : ℕ}
      (P : SmoothRep.{0,u,max u r} ℂ (GeneralLinear k F.Carrier))
      (R : SmoothRep.{0,u,max u r} ℂ (GeneralLinear l F.Carrier))
      (U M : Subgroup (GeneralLinear n F.Carrier))
      (f : M →* GeneralLinear k F.Carrier × GeneralLinear l F.Carrier),
    let Δ := H.seg
    let goal := H.Action U M (Rep.of ((external P.representation R.representation).comp f))
    (∀ (h : 1 < Δ.length),
      let q := Δ.length-1
      Realizes T (T.singletonSegment Δ.last) P →
      Realizes T (Δ.initial q (by dsimp [q]; omega)) R →
      (∃ e j, LastChart Δ H.degree q (Nat.sub_pos_of_lt h)
        (Nat.sub_lt (Nat.zero_lt_of_lt h) Nat.one_pos) e j U M f) →
      goal) ∧
    ∀ a : GeneralLinear k F.Carrier ≃ₜ* GeneralLinear k F.Carrier,
      Realizes T (T.singletonSegment Δ.base) (SmoothRep.pullback a P) →
      (∀ h : 1 < Δ.length,
        Realizes T (Δ.terminal 1 h) R →
        (∃ e j, FirstChart Δ H.degree 1 Nat.one_pos h e j a U M f) → goal) ∧
      (Δ.length = 1 → Module.finrank ℂ R = 1 → (∃ e, PointChart T e a U M f) → goal)

end Langlands.Endoscopy.CoTempered
