import Langlands.Endoscopy.SimultaneousTransfer.Bifactor
import Langlands.Endoscopy.Data.SL2NormOneDual
import Langlands.Endoscopy.Weighted.DescendedTorusPairing
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.Weil.Local.SepClosedTopology

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme LocalDuality Principal Weighted
open Langlands.Weil.Local.SepClosed Data.SL2EllipticTorus

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "K" => AlgebraicClosure F
local notation "πW" => localProjection F (AlgebraicClosure F)
local notation "ρ" => torusAction F (AlgebraicClosure F) T

/-- Action on the geometric dual torus by the local Weil projection and
contragredience on the cocharacter lattice. -/
def torusWeilAction : torusActions (WeilSide F) (geometricDual F K T) :=
  latticeDualAction ρ (ContinuousMonoidHom.toMonoidHom πW)

theorem exists_weil_action (hT : IsTorus T.toGrp) (σ : GaloisSide F) :
    ∃ w : WeilSide F, ρ (πW w) = ρ σ := by
  obtain ⟨L, hL, he⟩ := torusLatticeGaloisContinuity F K T
    (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure T hT)
  have ho := L.fixingSubgroup_isOpen.preimage
    (show Continuous (fun δ : GaloisSide F => σ⁻¹ * δ) from continuous_const.mul continuous_id)
  obtain ⟨w, hw⟩ := (localProjection_denseRange F K).exists_mem_open ho ⟨σ, by simp⟩
  refine ⟨w, ?_⟩
  have hfix : ρ (σ⁻¹ * πW w) = 1 := (he _ ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hw)).2
  calc
    ρ (πW w) = ρ (σ * (σ⁻¹ * πW w)) := by rw [mul_inv_cancel_left]
    _ = ρ σ := by rw [map_mul, hfix, mul_one]

theorem weil_fixed_iff (hT : IsTorus T.toGrp) (b : geometricDual F K T) :
    (∀ w, torusWeilAction T w b = b) ↔ b ∈ fixedDual ρ := by
  constructor
  · intro h σ x
    obtain ⟨w, hw⟩ := exists_weil_action T hT σ
    have he := DFunLike.congr_fun (h w⁻¹) (ofAdd x)
    change b (ofAdd (ρ (πW w⁻¹)⁻¹ x)) = b (ofAdd x) at he
    have hinv : πW w⁻¹ = (πW w)⁻¹ := map_inv (πW) w
    rw [hinv, inv_inv, hw] at he
    exact he
  · intro h w
    exact MonoidHom.ext fun x => h (πW w)⁻¹ x.toAdd

/-- A quotient of the degree-one Weil coefficients with values in the dual
of `T`. The quotient kills the differential. -/
structure WeilProjection {U V : Type u} [CommGroup U] [CommGroup V]
    (Y : TorusComplex (WeilSide F) U V) where
  q : V →* geometricDual F K T
  equivariant : ∀ σ v, q (Y.act₁ σ v) = torusWeilAction T σ (q v)
  killed : ∀ u, q (Y.d u) = 1

namespace WeilProjection
variable {T} {U V : Type u} [CommGroup U] [CommGroup V] {Y : TorusComplex (WeilSide F) U V}
  (Q : WeilProjection T Y) (hT : IsTorus T.toGrp)

def projection := TorusComplex.projection (B' := geometricDual F K T) Y (torusWeilAction T)
  Q.q Q.equivariant Q.killed

def point {z : (WeilSide F → U) × V} (hz : Y.IsCycle z) : fixedDual ρ :=
  ClassPairing.dualPoint (fun b => (weil_fixed_iff T hT b).mp) (Q.projection.cycle hz)

theorem point_val {z : (WeilSide F → U) × V} (hz : Y.IsCycle z) :
    (Q.point hT hz).val = Q.q z.2 := rfl

theorem point_boundary {z : (WeilSide F → U) × V} (hz : Y.IsCycle z)
    (v : U) (hv : Y.IsCycle (z * Y.boundary v)) : Q.point hT hv = Q.point hT hz := by
  apply Subtype.ext
  change Q.q (z.2 * Y.d v) = Q.q z.2
  rw [map_mul, Q.killed]
  exact mul_one (Q.q z.2)

variable {A B : Type u} [CommGroup A] [CommGroup B] {X : TorusComplex (GaloisSide F) A B}
  (j : KernelTorusMap (affinePoints T.toGrp (CommAlgCat.of F (AlgebraicClosure F))) X)
  (P : TorusComplex.Pairing X Y)

/-- Adjointness for the Tate pairing with its actual Weil action. -/
def Adjoint : Prop := TorusComplex.Natural j.classMap Q.projection
  (tateClassPairing F K T hT (torusWeilAction T) (fun b => (weil_fixed_iff T hT b).mp)) P

theorem character {z : (WeilSide F → U) × V} (hz : Y.IsCycle z)
    (h : Q.Adjoint hT j P) : j.character P hz = descendedTate F K T hT (Q.point hT hz) :=
  descendedTate_restrict F K T hT j P (torusWeilAction T) (fun b => (weil_fixed_iff T hT b).mp)
    Q.q Q.equivariant Q.killed h hz _ rfl

end WeilProjection
end Langlands.Endoscopy.SimultaneousTransfer
