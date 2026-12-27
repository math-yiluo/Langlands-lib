import Langlands.Endoscopy.GeometricTransfer.KHalfComparison
import Langlands.Endoscopy.GeometricTransfer.KEnclosingCharacters
import Langlands.Endoscopy.GeometricTransfer.KCycleRows
import Langlands.GroupScheme.Rational.CharacterLatticeProof
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Torus.BaseChange
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Weil variations for an enclosing maximal torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer RealPhase RealCycles

namespace RealPhase
open GaloisPointComparison

theorem moduleOf_lattice {T : CommGroupScheme (Spec (CommRingCat.of ℝ))} (hT : IsTorus T.toGrp) :
    Module.Free ℤ (Additive (moduleOf T)) ∧ Module.Finite ℤ (Additive (moduleOf T)) := by
  have h : IsTorus (baseChanged ℝ (AlgebraicClosure ℝ) T.toGrp) := hT.baseChange
  exact rationalCharacterLattice _ _ h.isConnectedReductive_of_fieldSplitting

theorem subgroup_lattice {M : Type} [CommGroup M] (N : Subgroup M)
    (h : Module.Free ℤ (Additive M) ∧ Module.Finite ℤ (Additive M)) :
    Module.Free ℤ (Additive N) ∧ Module.Finite ℤ (Additive N) := by
  obtain ⟨hf, hn⟩ := h
  let i : Additive N →ₗ[ℤ] Additive M := N.subtype.toAdditive.toIntLinearMap
  have hi : Function.Injective i := fun a b he => congrArg Additive.ofMul
    (Subtype.ext (congrArg Additive.toMul he))
  let e := LinearEquiv.ofInjective i hi
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩

end RealPhase

namespace KFrame
variable {K : MW.KSpace} {p : K.points} (m : RegularModel (K.θ p.1) p.2)
  (hθ : FiniteGeometricOuterOrder (K.θ p.1)) (E : m.EnclosingTorus)
local notation "P" => (enclosingPresentation m hθ E)
local notation "H" => (classSubgroup m hθ)
local notation "D" => (fullCoordinates m hθ)
local notation "A" => (affinePoints m.full.toGrp (CommAlgCat.of ℝ (AlgebraicClosure ℝ)))

local instance : Module.Free ℤ (Additive (moduleOf E.T)) := (moduleOf_lattice E.maximal.1).1
local instance : Module.Free ℤ (Additive (P).r.ker) :=
  (subgroup_lattice (P).r.ker (moduleOf_lattice E.maximal.1)).1

/-- Change the dual cycle along the cocharacter of the enclosing torus. -/
def enclosingWeil (x : (D).anti) (t : moduleOf E.T) (ht : (P).r t = x.val) : Variation A :=
  (P).weilVariation x t ht

theorem enclosingWeil_character (x : (D).anti) (t : moduleOf E.T) (ht : (P).r t = x.val) :
    (enclosingWeil m hθ E x t ht).character.comp (H).subtype = classSign m hθ x := by
  unfold enclosingWeil
  rw [Presentation.weil_character]
  rfl

theorem exists_enclosingWeil (χ : H →* ℂˣ) :
    ∃ (x : (D).anti) (t : moduleOf E.T) (ht : (P).r t = x.val),
      (enclosingWeil m hθ E x t ht).character.comp (H).subtype = χ := by
  obtain ⟨x, hx⟩ := classSign_surjective m hθ χ
  obtain ⟨t, ht⟩ := (P).onto x.val
  exact ⟨x, t, ht, (enclosingWeil_character m hθ E x t ht).trans hx⟩

end KFrame

namespace KDiagram.OrbitRows
open KFrame KOrbital
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} {p : K.points}
  {m : RegularModel (K.θ p.1) p.2} {hθ : FiniteGeometricOuterOrder (K.θ p.1)}
  {I J : Type} {a : I → Column K} {δ : J → Z.RegularRow R}
  {B : Z.OrbitRows R p m hθ a δ}

theorem enclosing_shift {j k : J} (E : m.EnclosingTorus) (x : (fullCoordinates m hθ).anti)
    (t : moduleOf E.T) (ht : (enclosingPresentation m hθ E).r t = x.val)
    (hc : B.CycleChange (enclosingWeil m hθ E x t ht) j k) : B.Shift (classSign m hθ x) j k := by
  rw [← enclosingWeil_character m hθ E x t ht]
  exact CycleChange.shift (B := B) (D := enclosingWeil m hθ E x t ht) hc

end KDiagram.OrbitRows
end Langlands.Endoscopy.GeometricTransfer
