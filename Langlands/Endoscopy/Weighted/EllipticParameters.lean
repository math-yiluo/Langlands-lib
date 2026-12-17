import Langlands.Endoscopy.Weighted.EndoscopicLifts
import Langlands.LinearAlgebra.GMFamilySplittingMeasures

/-! # Common parameters for the two induced elliptic expansions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open scoped RealInnerProductSpace

universe u v w l k

variable {T : Type u} {B : Type v} [CommGroup T] [CommGroup B]

/-- A map on the groups translating two parameters, respecting their stabilizers. -/
structure LiftProjection (C : LiftCoset T) (D : LiftCoset B) where
  τ : T →* B
  ambient : C.fixedG ≤ D.fixedG.comap τ
  levi : C.fixedM ≤ D.fixedM.comap τ

namespace LiftProjection
variable {C : LiftCoset T} {D : LiftCoset B} (f : LiftProjection C D)

/-- Transport `s z` to `s̄ τ(z)` modulo the target ambient centre. -/
def project (x : C.Lift) : D.Lift :=
  ⟨QuotientGroup.mk D.s * QuotientGroup.map C.fixedG D.fixedG f.τ f.ambient
    (QuotientGroup.mk C.s⁻¹ * x.val), by
      obtain ⟨z, hz⟩ := x.property
      refine ⟨⟨f.τ z.val, f.levi z.property⟩, ?_⟩
      rw [← hz, ← QuotientGroup.mk_mul, inv_mul_cancel_left, QuotientGroup.map_mk]
      rfl⟩

/-- Index of the inverse image of the target stabilizer inside the source translations,
relative to the source stabilizer. -/
def fiberIndex : ℕ := C.fixedG.relIndex (D.fixedG.comap f.τ ⊓ C.fixedM)

end LiftProjection

/-- The endoscopic parameters, maps on Levi subgroups, and their real spaces in the
common Euclidean coordinates of §6.3 (4). `Λ` indexes the barred Levis over R.
The epsilon Levi type varies with the lift before imposing ellipticity. -/
structure EllipticDiagram (T : Type u) (B : Type v) (E : Type w) (Λ : Type l)
    [CommGroup T] [CommGroup B] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  twisted : EndoscopicLifts T
  barred : Λ → EndoscopicLifts B
  proj : ∀ L, LiftProjection twisted.toLiftCoset (barred L).toLiftCoset
  Epsilon : twisted.toLiftCoset.Lift → Type k
  forward : ∀ q, Λ → Epsilon q
  backward : ∀ q, Epsilon q → Λ
  aG : Submodule ℝ E
  aM : Submodule ℝ E
  aR : Submodule ℝ E
  aGs : twisted.toLiftCoset.Lift → Submodule ℝ E
  aL : Λ → Submodule ℝ E
  aε : ∀ q, Epsilon q → Submodule ℝ E

namespace EllipticDiagram
variable {E : Type w} {Λ : Type l} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (D : EllipticDiagram.{u,v,w,l,k} T B E Λ)

/-- Inclusions from (4), the two Levi constructions of (5)–(7), and the
interpretation of the two centre-index tests in real spaces. -/
structure Compatible : Prop where
  base_le : ∀ q, D.aG ≤ D.aGs q
  base_le_l : ∀ L, D.aG ≤ D.aL L
  gs_le : ∀ q, D.aGs q ≤ D.aM
  gs_le_eps : ∀ q L, D.aGs q ≤ D.aε q L
  m_le : D.aM ≤ D.aR
  l_le : ∀ L, D.aL L ≤ D.aR
  eps_le : ∀ q L, D.aε q L ≤ D.aR
  determines : Function.Injective D.aL
  section_eq : ∀ q L, D.forward q (D.backward q L) = L
  forward_le : ∀ q L, D.aL L ≤ D.aε q (D.forward q L)
  backward_le : ∀ q L, D.aε q L ≤ D.aL (D.backward q L)
  twisted_elliptic : ∀ q, centerIndex D.twisted.G (D.twisted.induced q) ≠ 0 ↔ D.aG = D.aGs q
  barred_elliptic : ∀ q L,
    centerIndex (D.barred L).G ((D.barred L).induced ((D.proj L).project q)) ≠ 0 ↔
    D.aL L = D.aε q (D.forward q L)

/-- The product of fixed centres needed from (15), only for complementary spaces. -/
def CenterProduct : Prop :=
  ∀ L, D.aM ⊔ D.aL L = D.aR → D.aM ⊓ D.aL L = D.aG →
    (D.barred L).fixedM = (D.barred L).fixedG ⊔ D.twisted.fixedM.map (D.proj L).τ

variable [FiniteDimensional ℝ E]

def dI (L : Λ) : ℝ := GMFamily.dDescent D.aM D.aG D.aR (D.aL L)

def dJ (q : D.twisted.toLiftCoset.Lift) (L : D.Epsilon q) : ℝ :=
  GMFamily.dDescent D.aM (D.aGs q) D.aR (D.aε q L)

/-- The barred summation set, with the nonzero determinant restriction. -/
abbrev I := Σ L : Λ, {_p : (D.barred L).inducedElliptic // D.dI L ≠ 0}

/-- The epsilon summation set. -/
abbrev J := Σ q : D.twisted.inducedElliptic, {L : D.Epsilon q.val // D.dJ q.val L ≠ 0}

/-- Conditions (9), (10), (11), (12), in order. -/
abbrev Common := {x : D.twisted.toLiftCoset.Lift × Λ //
  centerIndex D.twisted.G (D.twisted.induced x.1) ≠ 0 ∧
  centerIndex (D.barred x.2).G ((D.barred x.2).induced ((D.proj x.2).project x.1)) ≠ 0 ∧
  D.dI x.2 ≠ 0 ∧ D.dJ x.1 (D.forward x.1 x.2) ≠ 0}

def eI (x : D.Common) : D.I :=
  ⟨x.val.2, ⟨⟨(D.proj x.val.2).project x.val.1, x.property.2.1⟩, x.property.2.2.1⟩⟩

def eJ (x : D.Common) : D.J :=
  ⟨⟨x.val.1, x.property.1⟩, ⟨D.forward x.val.1 x.val.2, x.property.2.2.2⟩⟩

/-- Direct sum description of the relative spaces in (14). -/
def Splits (R Z M L : Submodule ℝ E) : Prop :=
  Disjoint (R ⊓ Mᗮ) (R ⊓ Lᗮ) ∧ (R ⊓ Mᗮ) ⊔ (R ⊓ Lᗮ) = R ⊓ Zᗮ

end EllipticDiagram

/-- Change of parameters (13), the two splittings (14), and comparison of Jacobians. -/
def EllipticParametersStatement (T : Type u) (B : Type v) (E : Type w) (Λ : Type l)
    [CommGroup T] [CommGroup B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ D : EllipticDiagram.{u,v,w,l,k} T B E Λ, D.Compatible → D.CenterProduct →
    Function.Bijective D.eJ ∧ Function.Surjective D.eI ∧
    (∀ p : D.I, Nat.card {x : D.Common // D.eI x = p} = (D.proj p.1).fiberIndex) ∧
    (Finite D.J → ∀ p : D.I, (D.proj p.1).fiberIndex ≠ 0) ∧
    (∀ L, D.dI L ≠ 0 ↔ EllipticDiagram.Splits D.aR D.aG D.aM (D.aL L)) ∧
    (∀ q L, D.dJ q L ≠ 0 ↔ EllipticDiagram.Splits D.aR (D.aGs q) D.aM (D.aε q L)) ∧
    (∀ L, D.dI L ≠ 0 → D.aM ⊔ D.aL L = D.aR ∧ D.aM ⊓ D.aL L = D.aG) ∧
    ∀ x : D.Common, D.dI x.val.2 = D.dJ x.val.1 (D.forward x.val.1 x.val.2)

end Langlands.Endoscopy.Weighted
