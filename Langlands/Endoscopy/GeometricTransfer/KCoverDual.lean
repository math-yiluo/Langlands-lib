import Langlands.Endoscopy.GeometricTransfer.KGeometricLift

/-! # Realization of all rational class characters on the covering complex -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.Weil.Archimedean SimultaneousTransfer RealPhase LocalDuality

namespace RealPhase.Presentation.LiftMap
local notation "Γ" => GaloisSide ℝ
variable {A B L M : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup L] [CommGroup M] {D : Coordinates conjugation A B}
  {P : Presentation D L} (F : P.LiftMap M) (d : D.anti) (m : L) (hm : P.r m = d.val)

/-- The Weil cycle on the lifting complex associated with a lift of a character. -/
def signCycle (hm : P.r m = d.val) : Arrow.Y M P.r.ker :=
  (P.pull F.square).push (P.halfMap.push (P.lift d m hm))

theorem signCycle_cycle : F.arrow.dual.IsCycle (F.signCycle d m hm) :=
  (P.pull F.square).cycle (P.halfMap.cycle (P.cycle d m hm))

theorem signCycle_point : (F.signCycle d m hm).2 = minusOne (F.a m) := rfl

theorem signCycle_complex (z : ℂˣ) : (F.signCycle d m hm).1 (RealWeil.ofComplex z) = 1 :=
  DFunLike.congr_fun (restrict_one (P.halfMap.cycle (P.cycle d m hm))) z

/-- The norm of the lift lies in the relation subgroup, even for a disconnected kernel. -/
def normRelation (hm : P.r m = d.val) : P.r.ker := ⟨m * P.source.τ m, by
  change P.r (m * P.source.τ m) = 1
  rw [map_mul, P.equivariant, hm, D.anti_eq, mul_inv_cancel]⟩

theorem signCycle_j : (F.signCycle d m hm).1 RealWeil.j = minusOne (normRelation d m hm) := by
  change minusOne ((P.lift d m hm).1 RealWeil.j) = _
  rw [← minusOne_inv (normRelation d m hm)]
  apply congrArg minusOne
  apply Subtype.ext
  change m⁻¹ * P.source.twist RealWeil.j m = (m * P.source.τ m)⁻¹
  rw [Characters.twist_apply, mul_inv]

theorem signCycle_inv : (F.signCycle d m hm)⁻¹ = F.signCycle d m hm := by
  apply Prod.ext
  · funext w
    change (minusOne ((P.lift d m hm).1 w))⁻¹ = minusOne ((P.lift d m hm).1 w)
    exact (map_inv minusOne ((P.lift d m hm).1 w)).symm.trans (minusOne_inv _)
  · change (minusOne (F.a m))⁻¹ = minusOne (F.a m)
    exact (map_inv minusOne (F.a m)).symm.trans (minusOne_inv _)

end RealPhase.Presentation.LiftMap

namespace KFrame
variable {K : MW.KSpace} {p : K.points} (m : RegularModel (K.θ p.1) p.2)
  (hθ : FiniteGeometricOuterOrder (K.θ p.1)) (E : m.EnclosingTorus)
local notation "C" => (torusChoice m E)
local notation "P" => (enclosingPresentation m hθ E)
local notation "F" => (coverLiftMap m hθ E)
local notation "H" => (classSubgroup m hθ)
local notation "D" => (fullCoordinates m hθ)
private local instance : Module.Free ℤ (Additive (moduleOf E.T)) := (moduleOf_lattice E.maximal.1).1
private local instance : Module.Finite ℤ (Additive (moduleOf E.T)) := (moduleOf_lattice E.maximal.1).2
private local instance : Module.Free ℤ (Additive (P).r.ker) :=
  (subgroup_lattice (P).r.ker (moduleOf_lattice E.maximal.1)).1
private local instance : Module.Finite ℤ (Additive (P).r.ker) :=
  (subgroup_lattice (P).r.ker (moduleOf_lattice E.maximal.1)).2
private local instance : Module.Free ℤ (Additive (moduleOf (C).scTorus)) :=
  (moduleOf_lattice (C).scPreimage_isTorus).1
private local instance : Module.Finite ℤ (Additive (moduleOf (C).scTorus)) :=
  (moduleOf_lattice (C).scPreimage_isTorus).2

abbrev CoverLift (z : CentralCocycle K p) := (F).Lift (z.liftCocycle m.toSemisimpleModel)

/-- The joint term obtained by pairing a lift of the transporter with the sign cycle. -/
def coverTerm (x : (D).anti) (t : moduleOf E.T) (ht : (P).r t = x.val)
    (z : CentralCocycle K p) (s : CoverLift m hθ E z) : RealCycles.Term :=
  Arrow.Joint.term (Q := (F).arrow) ⟨s.x, (F).signCycle x t ht, s.cycle,
    (F).signCycle_cycle x t ht⟩

theorem coverTerm_value (x : (D).anti) (t : moduleOf E.T) (ht : (P).r t = x.val)
    (z : CentralCocycle K p) (s : CoverLift m hθ E z) :
    (coverTerm m hθ E x t ht z s).value = classSign m hθ x (subgroupEquiv m hθ z.toClass) := by
  have hl : IsLocallyConstant (z.liftCocycle m.toSemisimpleModel).val := by
    let f : AlgebraicClosure ℝ →ₐ[ℝ] ℂ := IsAlgClosed.lift
    let : FiniteDimensional ℝ (AlgebraicClosure ℝ) :=
      FiniteDimensional.of_injective f.toLinearMap f.injective
    exact IsLocallyConstant.of_discrete _
  exact s.pair hl x t ht

theorem exists_coverTerm (χ : H →* ℂˣ) :
    ∃ (x : (D).anti) (t : moduleOf E.T) (ht : (P).r t = x.val),
      ∀ (z : CentralCocycle K p) (s : CoverLift m hθ E z),
        (coverTerm m hθ E x t ht z s).value = χ (subgroupEquiv m hθ z.toClass) := by
  obtain ⟨x, rfl⟩ := classSign_surjective m hθ χ
  obtain ⟨t, ht⟩ := (P).onto x.val
  exact ⟨x, t, ht, coverTerm_value m hθ E x t ht⟩

end KFrame
end Langlands.Endoscopy.GeometricTransfer
