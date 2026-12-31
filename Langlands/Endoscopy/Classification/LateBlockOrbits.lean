import Langlands.Endoscopy.Classification.LateStableEvaluation
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Outer orbits from ordered partitions of the global blocks -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical
open Langlands.Global Langlands.Stabilization.Global MulAction

namespace Langlands.Endoscopy.Classification
open GlobalPacket GlobalPacket.Exhaustion Packet
universe b m n

namespace Late
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [CompactSpace (AdeleQuotient E)] {c : E ≃+* E} (s : Blocks c) (k : ECR.Kind)

/-- An ordered partition, with the determinant condition in the orthogonal duals. -/
def blockCuts : Submodule (ZMod 2) (A s.Index) :=
  match k with
  | .symplectic | .evenO => s.family.plus
  | .oddSO | .unitary => ⊤

/-- Projection to the barred centralizer. -/
def barCut : blockCuts s k →ₗ[ZMod 2] components s k :=
  (s.family.centralRelations.mkQ.comp (blockCuts s k).subtype).codRestrict _ (by
    intro t
    cases k <;> first | exact Submodule.mem_top | exact ⟨t.val, t.property, rfl⟩)

variable {s k}

/-- The two choices of the central sign, before imposing admissibility. -/
def SameCut (x y : A s.Index) : Prop := ∃ a : ZMod 2, x - y = a • z s.Index

/-- The determinant on the minus summands. It is only used in orthogonal duals. -/
def cutDet (t : blockCuts s k) : A s.Index →ₗ[ZMod 2] ZMod 2 :=
  if k = .symplectic ∨ k = .evenO then
    s.family.det.comp ({
      toFun := fun x i => t.val i * x i
      map_add' := fun _ _ => by ext i; simp [mul_add]
      map_smul' := fun a x => by ext i; simp [mul_left_comm] } :
      A s.Index →ₗ[ZMod 2] A s.Index)
  else 0

/-- The determinant on one piece descends through the ambient central sign. -/
def side (t : blockCuts s k) : components s k →ₗ[ZMod 2] ZMod 2 :=
  (s.family.centralRelations.liftQ (cutDet t) (by
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, j, hij, rfl⟩
      change i = j at hij
      subst j
      rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from CharTwo.two_eq_zero, zero_smul]
      exact Submodule.zero_mem _
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, cutDet]
      split
      · next h =>
          simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, z, mul_one]
          rcases h with rfl | rfl <;> exact t.property
      · rfl)).comp (components s k).subtype

/-- The additional central sign of the two factors inside the determinant kernel. -/
def cutCenter (t : blockCuts s k) : Submodule (ZMod 2) (LinearMap.ker (side t)) :=
  (Submodule.span (ZMod 2) {barCut s k t}).comap (LinearMap.ker (side t)).subtype

/-- Order after imposing both determinant conditions and removing both central signs. -/
def cutOrder (t : blockCuts s k) : ℕ :=
  Nat.card (LinearMap.ker (side t) ⧸ (cutCenter t).toAddSubgroup)

variable (s k) {X : HeckeStage F} {J : Type b} (B : HeckeSystem X J)
    (S : Finset (FinitePlace F))

/-- Lift labels before division by the outer action. A label records an
ambient parameter copy and a choice of ordered block partition. -/
structure BlockLifts where
  data : Finset J
  original : ↥data
  Outer : ↥data → Type m
  [group : ∀ j, Group (Outer j)]
  [finite : ∀ j, Finite (Outer j)]
  Lift : ↥data → Type n
  [lifts : ∀ j, Fintype (Lift j)]
  [act : ∀ j, MulAction (Outer j) (Lift j)]
  copy : ∀ j, Lift j → Fin (orbitCount s k)
  cut : ∀ j, Lift j → blockCuts s k
  covers : B.active S ⊆ data

attribute [instance] BlockLifts.group BlockLifts.finite BlockLifts.lifts BlockLifts.act

namespace BlockLifts
variable {s k B S} (D : BlockLifts.{b,m,n} s k B S)

def center (j : D.data) : ℕ := if j = D.original then 1 else 2

/-- Classification on the ordered partitions and the two possible orientation counts. -/
structure Classified : Prop where
  all : ∀ a (t : blockCuts s k), ∃ j p, D.copy j p = a ∧ SameCut (D.cut j p).val t.val
  datum : ∀ j p j' p', D.copy j p = D.copy j' p' →
    SameCut (D.cut j p).val (D.cut j' p').val → j = j'
  conjugate : ∀ j p p', p ∈ orbit (D.Outer j) p' ↔
    D.copy j p = D.copy j p' ∧ SameCut (D.cut j p).val (D.cut j p').val
  trivial : ∀ j p, SameCut (D.cut j p).val 0 ↔ j = D.original
  orientations : ∀ j p, Nat.card (stabilizer (D.Outer j) p) =
    Nat.card (LinearMap.range (side (D.cut j p)))
  unit : B.iota D.original.val = 1
  coefficient : ∀ j : D.data, B.iota j.val =
    (D.center j : ℂ)⁻¹ * (Nat.card (D.Outer j) : ℂ)⁻¹

/-- Orbit indexing and the stabilizer maps on the same lift labels. -/
structure Count where
  index : (Σ j, orbitRel.Quotient (D.Outer j) (D.Lift j)) ≃ Fin (orbitCount s k) × components s k
  atLift : ∀ j p, index ⟨j, Quotient.mk'' p⟩ = (D.copy j p, barCut s k (D.cut j p))
  zero : ∀ j p, barCut s k (D.cut j p) = 0 ↔ j = D.original
  proj : ∀ j, D.Lift j → Multiplicative (components s k) →* D.Outer j
  image : ∀ j p, (proj j p).range = stabilizer (D.Outer j) p
  kernel : ∀ j p, Nat.card (proj j p).ker = D.center j * cutOrder (D.cut j p)

/-- The resulting incidence table, retaining the input lifts and their vectors. -/
def stable (h : D.Classified) (C : D.Count) : StableLifts.{b,m,n} s k B S where
  data := D.data
  covers := D.covers
  orbits := {
    Outer := D.Outer, Lift := D.Lift, index := C.index, center := D.center
    parts := fun j p => cutOrder (D.cut j p)
    proj := C.proj, image := C.image, kernel := C.kernel }
  iota := h.coefficient
  original := D.original
  unit := h.unit
  zero j p := by
    change (C.index ⟨j, Quotient.mk'' p⟩).2 = 0 ↔ _
    rw [C.atLift]
    exact C.zero j p
  vector j p := (D.cut j p).val
  represents j p := by
    change _ = (C.index ⟨j, Quotient.mk'' p⟩).2.val
    rw [C.atLift]
    rfl

end BlockLifts
end Late

/-- Classification by ordered cuts gives the elliptic count used at the globalized parameter. -/
def LateBlockOrbitsStatement : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [CompactSpace (AdeleQuotient E)] {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind}
    {X : HeckeStage F} {J : Type b} {B : HeckeSystem X J} {S : Finset (FinitePlace F)}
    (D : Late.BlockLifts.{b,m,n} s k B S), D.Classified → Nonempty D.Count

end Langlands.Endoscopy.Classification
