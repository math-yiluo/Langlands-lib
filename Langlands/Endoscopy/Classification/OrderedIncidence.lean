import Langlands.Endoscopy.Classification.OrderedCalibration
import Langlands.Endoscopy.Classification.OrderedTranslatedRows
import Langlands.Endoscopy.Classification.OrderedPartition
import Langlands.Endoscopy.SimultaneousTransfer.LeviChamberProof
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance

/-! # Geometric support for ordered Levi translates -/

noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open Langlands.GroupScheme SimultaneousTransfer LocalGroup LocalGroup.OrderedOrbits Packet
open scoped PointInstances
open private ChamberDescent.jInj ChamberDescent.jConj from
  Langlands.Endoscopy.SimultaneousTransfer.LeviChamberProof
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance high] LocalGroup.conjugation
universe u v w i g r o a b z
variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

namespace Datum
variable (m l : Datum F)

/-- Coordinates of a single Levi embedding. `chamber n` is tested on the
translated auxiliary point in the Levi, before inclusion. -/
structure Line (c : l.S.CentralMeasures) (r : l.S.TorusMeasures) where
  source : LeviCoordinates m.X.α l.X.α
  target : AuxiliaryLevi m.E l.E
  z : rationalPoints l.X.G
  w : rationalPoints l.H
  central : CentralNorm (l.localMatching c r) z w
  forward : LeviMatching.Forward source target.down m.N l.N
  stable : l.N.GaloisStable
  chamber : ℕ → Set (rationalPoints (geometricGroup l.H))
  reflects : ∀ n, target.up.GeometricChamber (chamber n)

variable {m l} {c : l.S.CentralMeasures} {r : l.S.TorusMeasures} (I : m.Line l c r)

/-- One incidence test over the algebraic closure. -/
def Line.Hit (n : ℕ) (δ : m.N.rows m.E) (d : l.N.rows l.E) : Prop :=
  I.w ^ n * d.val.val ∈ LeviCoordinates.rationalPart (I.chamber n) ∧
  geometricConjugate (Iso.refl m.H) (I.target.up.chart.j (I.w ^ n * d.val.val)) δ.val.val

omit [CharZero F] in
/-- At a fixed label the geometric chamber allows at most one translated
stable class. This need not give a unique packet label or a unique lift. -/
theorem Line.same_class {n : ℕ} {δ : m.N.rows m.E} {d d' : l.N.rows l.E}
    (h : I.Hit n δ d) (k : I.Hit n δ d') :
    geometricConjugate (Iso.refl l.H) (I.w ^ n * d.val.val) (I.w ^ n * d'.val.val) := by
  obtain ⟨x,hx⟩ := h.2.trans k.2.symm
  rw [← I.target.up.geometricInclusion_baseChangeBasePoint,
    ← I.target.up.geometricInclusion_baseChangeBasePoint] at hx
  obtain ⟨t,rfl⟩ := (I.reflects n).2.2 _ h.1 _ k.1 x hx
  refine ⟨t, ChamberDescent.jInj I.target.up ?_⟩
  exact (ChamberDescent.jConj I.target.up t _).symm.trans hx

/-- The ambient and Levi coordinates for a source occurrence, including
its matching pair in the shifted Levi chart. -/
def Line.Related (n : ℕ) (x : l.N.Pairs l.E) (y : m.N.Pairs m.E) : Prop :=
  ∃ x' : l.N.Pairs l.E, x'.val.1.val = I.w ^ n * x.val.1.val ∧
    x'.val.2 = I.z ^ n * x.val.2 ∧ m.Along l I.source I.target.up x' y

variable {A B P Q H K : LocalGroup.{g}} {O : OrderedOrbits A P H} {U : OrderedOrbits B Q K}
    {cm : m.S.CentralMeasures} {rm : m.S.TorusMeasures}
    (C : O.Classes (m.localMatching cm rm)) (D : U.Classes (l.localMatching c r))

/-- A common source and target comparison for the chosen rational lifts.
The equivalences act on the original occurrence indices. -/
def Line.Maps (n : ℕ) (δ : m.N.rows m.E) (d : l.N.rows l.E) : Prop :=
  (∃ e : Fin (U.source (D.row d)).count ≃ Fin (O.source (C.row δ)).count,
    ∀ j, I.Related n ((l.fibre D d).pair j) ((m.fibre C δ).pair (e j))) ∧
  (∃ e : (Fin (U.pos (D.row d)).count × Fin (U.neg (D.row d)).count) ≃
      (Fin (O.pos (C.row δ)).count × Fin (O.neg (C.row δ)).count),
    ∀ j, ∃ x, (rationalTwist (Iso.refl m.H)).conj x
      (I.target.up.chart.j (Mul.mul (α := rationalPoints l.H) (I.w ^ n) (D.target d j).val.val)) =
        (C.target δ (e j)).val.val)

end Datum

namespace Atlas.MeasuredRows
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} {A : Atlas F D} {Y : A.table.row.OrderedCuts x s}
    (M : A.MeasuredRows Y) {p : Y.P}
    (L : ∀ t, LeviRows.{g,b,z} F (Y.leviOrbits p t))

abbrev datum := rowDatum (D := D) x s M.entry

/-- A single choice, independent of the cut, the label and the power. -/
def lift (δ : Y.groupOrbits.Regular) : M.datum.N.rows M.datum.E :=
  (M.classes.covers δ).choose

theorem lift_row (δ : Y.groupOrbits.Regular) : M.classes.row (M.lift δ) = δ :=
  (M.classes.covers δ).choose_spec

abbrev Lines := ∀ t, M.datum.Line (L t).entry.m (L t).central (L t).tori

variable (I : M.Lines L)

/-- The supported labels and the actual rational lifts chosen for them. -/
structure Incidence where
  support : ∀ t, ℕ → Y.groupOrbits.Regular → Finset (Y.leviOrbits p t).Regular
  lower : ∀ t n δ, ↥(support t n δ) → (L t).entry.m.N.rows (L t).entry.m.E
  row : ∀ t n δ j, (L t).classes.row (lower t n δ j) = j.val
  hit : ∀ t n δ j, (I t).Hit n (M.lift δ) (lower t n δ j)

/-- Select one actual row over each nonempty chamber intersection. -/
def representatives (t : Y.rows.Weyl p) (n : ℕ) (δ : Y.groupOrbits.Regular) :
    Finset ((L t).entry.m.N.rows (L t).entry.m.E) :=
  if h : ∃ d, (I t).Hit n (M.lift δ) d then {h.choose} else ∅

theorem mem_representatives (t : Y.rows.Weyl p) (n : ℕ) (δ : Y.groupOrbits.Regular)
    (d) (h : d ∈ M.representatives L I t n δ) : (I t).Hit n (M.lift δ) d := by
  unfold representatives at h
  split at h
  · rename_i e
    rw [Finset.mem_singleton] at h
    exact h.symm ▸ e.choose_spec
  · exact (Finset.notMem_empty d h).elim

/-- Form the finite support by taking packet labels of the chosen lifts. -/
def incidence : M.Incidence L I where
  support t n δ := (M.representatives L I t n δ).image (L t).classes.row
  lower _ _ _ j := (Finset.mem_image.mp j.property).choose
  row _ _ _ j := (Finset.mem_image.mp j.property).choose_spec.2
  hit t n δ j := M.mem_representatives L I t n δ _ (Finset.mem_image.mp j.property).choose_spec.1

theorem support_nonempty (t : Y.rows.Weyl p) (n : ℕ) (δ : Y.groupOrbits.Regular) :
    ((M.incidence L I).support t n δ).Nonempty ↔ ∃ d, (I t).Hit n (M.lift δ) d := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_, (M.incidence L I).hit t n δ ⟨j,hj⟩⟩
  · intro h
    exact ⟨(L t).classes.row h.choose, Finset.mem_image_of_mem _ (by
      rw [representatives,dite_eq_left h]; exact Finset.mem_singleton_self _)⟩

theorem covers (t : Y.rows.Weyl p) (n : ℕ) (δ : Y.groupOrbits.Regular)
    (d : (L t).entry.m.N.rows (L t).entry.m.E) (hd : (I t).Hit n (M.lift δ) d) :
    ∃ j : ↥((M.incidence L I).support t n δ),
      geometricConjugate (Iso.refl (L t).entry.m.H) ((I t).w ^ n * d.val.val)
        ((I t).w ^ n * ((M.incidence L I).lower t n δ j).val.val) := by
  obtain ⟨j,hj⟩ := (M.support_nonempty L I t n δ).2 ⟨d,hd⟩
  exact ⟨⟨j,hj⟩, (I t).same_class hd ((M.incidence L I).hit t n δ ⟨j,hj⟩)⟩

theorem support_subsingleton (t : Y.rows.Weyl p) (n : ℕ) (δ : Y.groupOrbits.Regular) :
    (↑((M.incidence L I).support t n δ) : Set (Y.leviOrbits p t).Regular).Subsingleton := by
  change (↑((M.representatives L I t n δ).image (L t).classes.row) : Set (Y.leviOrbits p t).Regular).Subsingleton
  unfold representatives
  split <;> simp

variable {M L I}

/-- Keep the Weyl occurrence even when several labels give the same target cut. -/
abbrev Incidence.Source (S : M.Incidence L I) (n : ℕ) (δ : Y.groupOrbits.Regular) :=
  Σ t, ↥(S.support t n δ)

/-- Fixing one label leaves a single parameter for the pair of target lists. -/
abbrev Incidence.Target (S : M.Incidence L I) (t : Y.rows.Weyl p) (n : ℕ)
    (δ : Y.groupOrbits.Regular) := ↥(S.support t n δ)

namespace Incidence
variable (S : M.Incidence L I)
    (u : ∀ t n δ, S.Target t n δ → ℂˣ)

/-- A coefficient family on the geometric support, extended by zero.
The same finset occurs definitionally in both uses of the coefficients. -/
def coefficients (t : Y.rows.Weyl p) (n : ℕ) (δ : Y.groupOrbits.Regular) :
    (Y.leviOrbits p t).Regular →₀ ℂ where
  support := S.support t n δ
  toFun d := if h : d ∈ S.support t n δ then (u t n δ ⟨d,h⟩ : ℂ) else 0
  mem_support_toFun d := by
    split
    · rename_i hd
      exact iff_of_true hd (u t n δ ⟨d,hd⟩).ne_zero
    · rename_i hd
      exact iff_of_false hd (not_not.mpr rfl)

theorem coefficients_support (t n δ) :
    (S.coefficients u t n δ).support = S.support t n δ := rfl

theorem coefficients_apply (t n δ) (j : S.Target t n δ) :
    S.coefficients u t n δ j.val = (u t n δ j : ℂ) := by
  simp [coefficients,j.property]

end Incidence

end Atlas.MeasuredRows
end Langlands.Endoscopy.Classification.PacketTable.Orbital
