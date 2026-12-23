import Langlands.Endoscopy.CoTempered.RationalChangeGroup
import Langlands.Endoscopy.Classical.SplitBCRationalComparison
import Langlands.Endoscopy.Classical.TitsEvenSpecialTransport

/-! # Connected realizations on the determinant-one subgroups of orthogonal groups -/

noncomputable section
open scoped CategoryTheory.MonObj Classical Langlands.PadicField.CanonicalLocalField
namespace Langlands.Endoscopy
open CoTempered
universe u v

namespace CoTempered.ClassicalParabolics
variable {E G H : Type u} [Field E] [TopologicalSpace E] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] (C : ClassicalParabolics E G) (e : H ≃ₜ* G)
  {P : Subgroup H} {Q : Subgroup G} (hPQ : ∀ h, h ∈ P ↔ e h ∈ Q)

include hPQ in
theorem mem_changeGroup_iff : P ∈ (C.changeGroup e).parabolic ↔ Q ∈ C.parabolic := by
  have h : P.comap e.symm.toMonoidHom = Q := by
    ext x
    change e.symm x ∈ P ↔ x ∈ Q
    rw [hPQ, e.apply_symm_apply]
  change P.comap e.symm.toMonoidHom ∈ C.parabolic ↔ _
  rw [h]

include hPQ in
theorem maximal_changeGroup_iff :
    Maximal (fun S => S ∈ (C.changeGroup e).parabolic ∧ S ≠ ⊤) P ↔
    Maximal (fun S => S ∈ C.parabolic ∧ S ≠ ⊤) Q := by
  have htop : P = ⊤ ↔ Q = ⊤ := by
    refine ⟨fun h => top_unique ?_, fun h => top_unique ?_⟩
    · intro x _
      obtain ⟨y, rfl⟩ := e.surjective x
      exact (hPQ y).mp (by rw [h]; trivial)
    · exact fun y _ => (hPQ y).mpr (by rw [h]; trivial)
  have hm := C.mem_changeGroup_iff e hPQ
  constructor
  · intro h
    refine ⟨⟨hm.mp h.1.1, mt htop.mpr h.1.2⟩, ?_⟩
    intro S hS hle x hx
    obtain ⟨y, rfl⟩ := e.surjective x
    have hs : S.comap e.toMonoidHom ∈ (C.changeGroup e).parabolic :=
      (C.mem_changeGroup_iff e (Q := S) (fun _ => Iff.rfl)).mpr hS.1
    have hn : S.comap e.toMonoidHom ≠ ⊤ := by
      intro he
      apply hS.2
      apply top_unique
      intro z _
      obtain ⟨w,rfl⟩ := e.surjective z
      exact (show w ∈ S.comap e.toMonoidHom by rw [he]; trivial)
    exact (hPQ y).mp (h.2 ⟨hs, hn⟩ (fun z hz => hle ((hPQ z).mp hz)) hx)
  · intro h
    refine ⟨⟨hm.mpr h.1.1, mt htop.mp h.1.2⟩, ?_⟩
    intro S hS hle x hx
    have hs (y : H) : y ∈ S ↔ e y ∈ S.comap e.symm.toMonoidHom := by
      change _ ↔ e.symm (e y) ∈ S
      rw [e.symm_apply_apply]
    have hn : S.comap e.symm.toMonoidHom ≠ ⊤ := fun he =>
      hS.2 (top_unique fun y _ => (hs y).mpr (by rw [he]; trivial))
    apply (hPQ x).mpr
    refine h.2 ⟨hS.1, hn⟩ ?_ ((hs x).mp hx)
    intro z hz
    obtain ⟨w,rfl⟩ := e.surjective z
    exact (hs w).mp (hle ((hPQ w).mpr hz))
end CoTempered.ClassicalParabolics

namespace ClassicalTits.Even
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic)
open scoped EvenOrthogonal.MatrixModel.PadicPoints PadicFull
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}
/-- Transport any connected even orthogonal realization, for either discriminant,
to the determinant-one subgroup of the full matrix group. -/
def specialRealization {C : ClassicalParabolics F.Carrier (points m d)}
    (D : C.RationalRealization F.Carrier) :
    (C.changeGroup (specialEquiv F m d)).RationalRealization F.Carrier := D.changeGroup (specialEquiv F m d)

def specialNormalizedComparison {C : ClassicalParabolics F.Carrier (points m d)}
    (D : C.RationalRealization F.Carrier) :
    (specialRealization D).NormalizedComparison.{u,v} := (specialRealization D).normalizedComparison

theorem specialParabolic_maximal_iff (C : ClassicalParabolics F.Carrier (points m d))
    (s : StandardFlag m d) :
    Maximal (fun Q => Q ∈ (C.changeGroup (specialEquiv F m d)).parabolic ∧ Q ≠ ⊤) (specialParabolic fullParabolicStatement s).P ↔
      Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) (standardParabolic F (stableFlag s)).P :=
  C.maximal_changeGroup_iff (specialEquiv F m d) (mem_specialParabolic_P fullParabolicStatement s)

variable (s : StandardFlag m d)

/-- Carry the product chart onto the parabolic cut out of the full orthogonal group. -/
def restrictedLevi (L : ClassicalLevi F.Carrier (standardParabolic F (stableFlag s)).P) :
    ClassicalLevi F.Carrier (specialParabolic fullParabolicStatement s).P :=
  L.changeGroup (specialEquiv F m d) (mem_specialParabolic_P fullParabolicStatement s)

theorem restrictedLevi_parts (L : ClassicalLevi F.Carrier (standardParabolic F (stableFlag s)).P)
    (hM : L.M = (standardParabolic F (stableFlag s)).M)
    (hN : L.U = (standardParabolic F (stableFlag s)).N) :
    (restrictedLevi s L).M = (specialParabolic fullParabolicStatement s).M ∧
    (restrictedLevi s L).U = (specialParabolic fullParabolicStatement s).N := by
  constructor
  · ext x
    change (specialEquiv F m d) x ∈ L.M ↔ _
    rw [hM, mem_specialParabolic_M]
  · ext x
    change (specialEquiv F m d) x ∈ L.U ↔ _
    rw [hN, mem_specialParabolic_N]

def restrictedData {L : ClassicalLevi F.Carrier (standardParabolic F (stableFlag s)).P}
    {D : RationalRealization F.Carrier (points m d)} (R : L.RationalData D) :
    (restrictedLevi s L).RationalData (D.changeGroup (specialEquiv F m d)) :=
  R.changeGroup (specialEquiv F m d) (mem_specialParabolic_P fullParabolicStatement s)
end ClassicalTits.Even

namespace SplitBC.OddOrthogonal
open GeneralLinear
open scoped PadicPoints
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (n : ℕ)
local notation "𝕂" => F.Carrier

/-- All isometries for the same antidiagonal form as `points .oddSO`. -/
def fullPoints : Subgroup (GeneralLinear (size .oddSO n) 𝕂) :=
  UnitaryGroup.ofForm (AlgHom.id 𝕂 𝕂) (gram .oddSO n 𝕂)

/-- The determinant-one subgroup inside the odd orthogonal group. -/
def special : Subgroup (fullPoints F n) := (points .oddSO n 𝕂).comap (fullPoints F n).subtype

theorem mem_special_iff (g : fullPoints F n) : g ∈ special F n ↔ determinant g.val = 1 := by
  change g.val ∈ points .oddSO n 𝕂 ↔ _
  rw [points, Subgroup.mem_inf, ite_eq_left rfl, MonoidHom.mem_ker]
  exact and_iff_right g.property

/-- Both topologies are induced by the same ambient matrix coordinates. -/
def specialEquiv : special F n ≃ₜ* points .oddSO n 𝕂 where
  toFun h := ⟨h.val.val, h.property⟩
  invFun g := ⟨⟨g.val, g.property.1⟩, g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

namespace PadicSpecial
scoped instance locallyCompactSpace : LocallyCompactSpace (special F n) :=
  (specialEquiv F n).toHomeomorph.isClosedEmbedding.locallyCompactSpace
scoped instance totallyDisconnectedSpace : TotallyDisconnectedSpace (special F n) := by
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace 𝕂 (size .oddSO n)
  infer_instance
end PadicSpecial
open scoped PadicSpecial

def specialRealization :
    ((rationalSystem F .oddSO n).changeGroup (specialEquiv F n)).RationalRealization 𝕂 :=
  (SplitBC.rationalParabolics F .oddSO n).changeGroup (specialEquiv F n)

def specialNormalizedComparison : (specialRealization F n).NormalizedComparison.{u,v} :=
  (specialRealization F n).normalizedComparison
end SplitBC.OddOrthogonal
end Langlands.Endoscopy
