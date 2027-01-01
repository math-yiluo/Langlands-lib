import Langlands.Stabilization.Descent.UnitaryChart
import Langlands.Stabilization.TwistedElliptic.MWParameters

/-! # Diagonal coinvariants and the two Weyl groups at the unitary identity -/

noncomputable section
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Descent

open TwistedElliptic

namespace UnitaryOrbit

/-- Entrywise Galois action in the two product coordinates. -/
def onUnit (σ : Gal ℚ) (x : Kˣ) : Kˣ := Units.map σ.toMonoidHom x

/-- A diagonal frame of the given quasi-split chart, with its actual conorm. -/
structure Diagonal (C : Chart) where
  A : MW.Frame C.L
  torus : ∀ y, y ∈ A.T.incl.range ↔ ∀ i j, i ≠ j → C.m y i j = 0
  upper : ∀ y, y ∈ MW.borel A.P ↔ ∀ i j, j < i → C.m y i j = 0
  ab : A.T.Target ≃* Kˣ × Kˣ
  products : ∀ t : A.T.Points, let X := C.m (A.T.incl t)
    ((ab (A.T.conorm t)).1 : K) = X 0 0 * X 1 1 ∧
    ((ab (A.T.conorm t)).2 : K) = X 0 0 * X 2 2

/-- Invert either coordinate independently. -/
def signs (r s : Bool) (z : Kˣ × Kˣ) : Kˣ × Kˣ :=
  (if r then z.1⁻¹ else z.1, if s then z.2⁻¹ else z.2)

namespace Diagonal

variable {C : Chart} (F : Diagonal C)

/-- The image of `d` in the product coordinates. -/
def mu := F.ab.symm (-1, 1)

/-- The stabilizer of the positive system at `q` inside the stabilizer of `mu`. -/
def chamber (q : Geom C.L.group) : Set (MulAut F.A.T.Target) :=
  {w | w ∈ F.A.T.weyl ∧ w F.mu = F.mu ∧
    ∃ n, F.A.T.Carries F.A.T n w ∧ F.A.Based n 1 q q}

end Diagonal
end UnitaryOrbit

open UnitaryOrbit

open Classical in
/-- Use the pinned torus and compute both linear action and central translation. -/
def UnitaryFrameStatement : Prop :=
  ∀ C : Chart, Nonempty (Diagonal C) ∧
    ∀ F : Diagonal C,
      (∀ x, C.m x = g C.a → F.A.T.Represents (C.q x) F.mu) ∧
      ∀ σ : Gal ℚ,
        (∀ y, F.ab (σ • y) = (onUnit σ (F.ab y).1, onUnit σ (F.ab y).2)) ∧
        F.ab (F.A.T.centralTwist C.D σ) = if outer C.a σ then (-1, -1) else 1

/-- The ambient fixed Weyl group, the connected Weyl group and the stabilizer
of the positive system of the connected centralizer. -/
def UnitaryWeylStatement : Prop :=
  ∀ (C : Chart) (F : Diagonal C) (x : Geom C.L.group), C.m x = g C.a →
    let q := C.q x
    (∀ w : MulAut F.A.T.Target, w ∈ F.A.T.weyl ↔ ∃ r s : Bool,
      (∀ y, F.ab (w y) = signs r s (F.ab y)) ∨
      (∀ y, F.ab (w y) = signs r s (F.ab y).swap)) ∧
    (∀ w : MulAut F.A.T.Target, w ∈ F.A.localWeyl q ↔
      ∃ r s : Bool, ∀ y, F.ab (w y) = signs r s (F.ab y)) ∧
    (∀ w ∈ F.A.T.weyl, w F.mu = F.mu ↔ w ∈ F.A.localWeyl q) ∧
    Nat.card F.A.T.weyl = 8 ∧ Nat.card (F.A.localWeyl q) = 4 ∧
    F.chamber q = {1}

end Langlands.Stabilization.Descent
