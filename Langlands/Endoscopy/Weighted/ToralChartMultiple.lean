import Langlands.Endoscopy.Weighted.ToralDescent
import Langlands.Endoscopy.Weighted.PairedToralLabelProof
import Langlands.Ngo.Nonstandard.TorusRealization

/-! # Torus maps representing a multiple of a rational comparison, on Lie vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.SplittingFieldLift

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {F : Type u} [Field F] {A B : BasedDatum} {ψ : Isogeny A B}
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom T.toGrp.X.hom] [IsAffineHom U.toGrp.X.hom]

local notation "Ω" => SeparableClosure F
local notation "CB" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- If `f` represents `n` times the rational comparison of characters, its
differential carries the realization of toral values `X` to the realization of
`n` times their toral transport. -/
theorem target_lift_multiple (hs : IsSplitTorus ((CB).obj T).toGrp)
    (hu : IsSplitTorus ((CB).obj U).toGrp) (e : A.X ≃ₗ[ℤ] geometricCharacters T)
    (d : B.X ≃ₗ[ℤ] geometricCharacters U) {n : ℕ} {f : T ⟶ U}
    (hf : RepresentsMultiple e d ψ.pull n f) (h : ToralUnits ψ Ω) (X : ToralPoint A Ω) :
    Lie.targetMap (CommGroupScheme.groupHom f) Ω (toralCoordinate.lift hs e X).toMul =
      (toralCoordinate.lift hu d (n • toralTransport ψ Ω h X)).toMul := by
  apply toralCoordinate.ext F Ω U hu
  intro χ
  obtain ⟨y, rfl⟩ := d.surjective χ
  rw [toralCoordinate.target, toralCoordinate.lift_apply]
  have hz : (CB).map f ≫ d y =
      e (e.symm (characterLattice.pullback ((CB).map f) (d y))) :=
    (e.apply_symm_apply _).symm
  rw [hz, toralCoordinate.lift_apply, LinearMap.smul_apply, ← map_nsmul]
  refine (toralTransport_eval h X ?_).symm
  rw [map_nsmul, map_nsmul]
  exact (hf y).symm

end Langlands.Endoscopy.Weighted.SplittingFieldLift
