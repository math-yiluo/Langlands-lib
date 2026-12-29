import Langlands.Endoscopy.GeometricTransfer.KCoverDual
import Langlands.Endoscopy.GeometricTransfer.KCharacterBlock

/-! # Character blocks from changes of Weil cycles on the covering complex -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer RealPhase RealCycles

def RealPhase.Arrow.identity {M N : Type} [CommGroup M] [CommGroup N] (Q : Arrow M N) :
    Q.Square Q := ⟨MonoidHom.id _, MonoidHom.id _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

namespace KDiagram.OrbitRows
open KFrame KOrbital Transfer
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} {p : K.points}
  {m : RegularModel (K.θ p.1) p.2} {hθ : FiniteGeometricOuterOrder (K.θ p.1)}
  {I J : Type} {a : I → Column K} {δ : J → Z.RegularRow R}
  (B : Z.OrbitRows R p m hθ a δ) (E : m.EnclosingTorus)
local notation "P" => (enclosingPresentation m hθ E)
local notation "F" => (coverLiftMap m hθ E)
local notation "D" => (fullCoordinates m hθ)

/-- Corrected transporters and their geometric lifts for all columns of an orbit. -/
structure CoverColumns (m : RegularModel (K.θ p.1) p.2)
    (hθ : FiniteGeometricOuterOrder (K.θ p.1)) (E : m.EnclosingTorus) (a : I → Column K) where
  z : I → CentralCocycle K p
  represents : ∀ i, (z i).Represents (pointOf (a i))
  lift : ∀ i, CoverLift m hθ E (z i)

include B in
theorem coverColumns_nonempty : Nonempty (CoverColumns m hθ E a) := by
  have h (i : I) : ∃ z : CentralCocycle K p, z.Represents (pointOf (a i)) :=
    (CentralCocycle.exists_iff K p _).mpr ((B.orbit _).mp
      (Z.inRow_mem R (δ B.base) ((B.reps B.base _).mpr ⟨i, rfl⟩)))
  choose z hz using h
  exact ⟨⟨z, hz, fun i => (exists_coverLift m hθ E (z i)).some⟩⟩

variable {B E}
private local instance : Module.Free ℤ (Additive (moduleOf E.T)) := (moduleOf_lattice E.maximal.1).1
private local instance : Module.Finite ℤ (Additive (moduleOf E.T)) := (moduleOf_lattice E.maximal.1).2
private local instance : Module.Free ℤ (Additive (P).r.ker) :=
  (subgroup_lattice (P).r.ker (moduleOf_lattice E.maximal.1)).1
private local instance : Module.Finite ℤ (Additive (P).r.ker) :=
  (subgroup_lattice (P).r.ker (moduleOf_lattice E.maximal.1)).2
private local instance : Module.Free ℤ (Additive (moduleOf (torusChoice m E).scTorus)) :=
  (moduleOf_lattice (torusChoice m E).scPreimage_isTorus).1
private local instance : Module.Finite ℤ (Additive (moduleOf (torusChoice m E).scTorus)) :=
  (moduleOf_lattice (torusChoice m E).scPreimage_isTorus).2

namespace CoverColumns
variable (W : CoverColumns m hθ E a) (r : I → RootProduct ℝ)
  (y : I → Arrow.Y (moduleOf (torusChoice m E).scTorus) (enclosingPresentation m hθ E).r.ker)
  (hy : ∀ i, (coverLiftMap m hθ E).arrow.dual.IsCycle (y i))
  (d : (fullCoordinates m hθ).anti) (t : moduleOf E.T) (ht : (enclosingPresentation m hθ E).r t = d.val)

def joint (hy : ∀ i, (F).arrow.dual.IsCycle (y i)) (i : I) : (F).arrow.Joint :=
  ⟨(W.lift i).x, y i, (W.lift i).cycle, hy i⟩

def relative (hy : ∀ i, (F).arrow.dual.IsCycle (y i)) : Relative I :=
  ⟨r, fun i => (W.joint y hy i).term⟩

/-- Change every Weil cycle by the same two-torsion cycle of the covering complex. -/
def shifted (hy : ∀ i, (F).arrow.dual.IsCycle (y i)) (ht : (P).r t = d.val) : Relative I :=
  W.relative r (fun i => y i / (F).signCycle d t ht)
    (fun i => Arrow.dual_div (hy i) ((F).signCycle_cycle d t ht))

theorem shift {j k : J} {s : Bool} (hb : B.Formula s j (W.relative r y hy))
    (hk : B.Formula s k (W.shifted r y d t hy ht)) : B.Shift (classSign m hθ d) j k := by
  apply enclosing_shift E d t ht
  refine ⟨s, W.relative r y hy, W.shifted r y d t hy ht, hb, hk, fun i =>
    ⟨rfl, W.z i, W.represents i, ?_⟩⟩
  exact Arrow.Joint.relates P d t ht (F).arrow.identity (F).square (W.joint y hy i)
    (W.lift i).cycle ⟨1, Arrow.push_one (F).arrow.geometric (W.lift i).x⟩
    ⟨(W.lift i).v, (W.lift i).projects⟩

variable (B)

/-- Realization of the original and modified relative factors by rows of the family. -/
def Available (W : CoverColumns m hθ E a) : Prop :=
  ∀ j, ∃ (s : Bool) (r : I → RootProduct ℝ) (y : I → Arrow.Y (moduleOf (torusChoice m E).scTorus) (P).r.ker)
      (hy : ∀ i, (F).arrow.dual.IsCycle (y i)),
    B.Formula s j (W.relative r y hy) ∧
    ∀ (d : (D).anti) (t : moduleOf E.T) (ht : (P).r t = d.val),
      ∃ k, B.Formula s k (W.shifted r y d t hy ht)

variable {B W}

theorem Available.allows (h : W.Available B) (χ : classSubgroup m hθ →* ℂˣ) : B.Allows χ := by
  obtain ⟨d, rfl⟩ := classSign_surjective m hθ χ
  obtain ⟨t, ht⟩ := (P).onto d.val
  intro j
  obtain ⟨s, r, y, hy, hb, h'⟩ := h j
  obtain ⟨k, hk⟩ := h' d t ht
  exact ⟨k, W.shift r y hy d t ht hb hk⟩

theorem Available.separates (h : W.Available B) : B.Separates := by
  intro x hx
  obtain ⟨d, hd⟩ := classSign_detect m hθ x hx
  refine ⟨_, h.allows (classSign m hθ d), ?_⟩
  rw [hd]
  intro he
  have hu : (-1 : ℂ) = 1 := congrArg Units.val he
  norm_num at hu

end CoverColumns
end KDiagram.OrbitRows
end Langlands.Endoscopy.GeometricTransfer
