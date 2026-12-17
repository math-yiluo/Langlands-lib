import Mathlib.GroupTheory.Index
import Mathlib.Data.Rat.Cast.Defs

/-! # Induced elliptic parameters and dual centre indices -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe u
variable {T : Type u} [CommGroup T]

/-- `[Z' : Z' ∩ Z]`, with value zero for infinite index. -/
def centerIndex (Z Z' : Subgroup T) : ℕ := Z.relIndex Z'

/-- The Levi parameter and the two centres fixed by both the twist and Galois. -/
structure LiftCoset (T : Type u) [CommGroup T] where
  s : T
  fixedG : Subgroup T
  fixedM : Subgroup T
  fixed_le : fixedG ≤ fixedM

namespace LiftCoset
variable (C : LiftCoset T)

/-- The image of `s fixedM` modulo `fixedG`, before ellipticity. -/
def Lift := {q : T ⧸ C.fixedG // ∃ z : C.fixedM,
    QuotientGroup.mk (C.s * z.val) = q}

/-- The class of the chosen parameter. -/
def base : C.Lift := ⟨QuotientGroup.mk C.s, 1, by simp⟩

end LiftCoset

/-- Centre data in a common dual torus. `M'` and `induced` use their own
endoscopic Galois actions. `G` and `M` are the comparison subgroups in
the intersection formula. -/
structure EndoscopicLifts (T : Type u) [CommGroup T] extends LiftCoset T where
  G : Subgroup T
  M : Subgroup T
  G_le_M : G ≤ M
  fixedG_le : fixedG ≤ G
  fixedM_le : fixedM ≤ M
  M' : Subgroup T
  levi_elliptic : centerIndex M M' ≠ 0
  induced : toLiftCoset.Lift → Subgroup T

namespace EndoscopicLifts
variable (D : EndoscopicLifts T)

/-- Ellipticity tested by finiteness of the index in the fixed induced centre. -/
def inducedElliptic := {q : D.toLiftCoset.Lift // centerIndex D.G (D.induced q) ≠ 0}

def leviIndex : ℕ := centerIndex D.M D.M'

def ambientIndex (q : D.inducedElliptic) : ℕ := centerIndex D.G (D.induced q.val)

/-- The coefficient `i` of an elliptic lift. -/
def coefficient (q : D.inducedElliptic) : ℚ := D.leviIndex / (D.ambientIndex q : ℚ)

/-- The base class when its induced datum is elliptic. -/
def base (h : centerIndex D.G (D.induced D.toLiftCoset.base) ≠ 0) : D.inducedElliptic :=
  ⟨D.toLiftCoset.base, h⟩

/-- If the base has the original fixed centre, it contributes an elliptic lift.
For `s = 1` this gives the distinguished term of the trivial-datum recursion. -/
def trivialLift (h : D.induced D.toLiftCoset.base = D.fixedG) :
    D.inducedElliptic :=
  D.base (by rw [h, centerIndex, Subgroup.relIndex_eq_one.mpr D.fixedG_le]; decide)

end EndoscopicLifts
end Langlands.Endoscopy.Weighted
