import Langlands.Endoscopy.Weighted.LeviGeometricLifts
import Langlands.Endoscopy.Weighted.ShiftedCompactCharacter
import Langlands.Endoscopy.Weighted.ShiftedOrbit

/-! # Rational conjugation of the shifted Lie factor -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection GeometricLie RationalLie StableOrbit GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

section
variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosure F K]
  {p : DiagramPinned F K} {X : p.lie} (B : ShiftedClass p X)

/-- Fix lifts once for the entire shifted class. -/
def decomposition : RationalLifts.Decomposition (p := p) (n := B.n) B.D.f :=
  let _ : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  Classical.choice (RationalLifts.exists_decomposition B.D.f B.D.cover)

namespace Projection
variable {B} (A : B.Projection)

/-- Translation by the central parameter drops out of the action equation. -/
theorem differential_act (r : rationalPoints B.n.group) (y : p.lie) :
    letI := A.act
    Lie.targetMapLinear B.D.f F (r • y) = r • Lie.targetMapLinear B.D.f F y := by
  let := A.act
  obtain ⟨w, _, hz⟩ := B.transports
  have h := A.shift r y
  let r' := AffineWeil.sectionsCoeffEquiv F B.n.group r
  change Lie.targetMapLinear B.D.f F (r • y) + B.Z =
    adjoint B.n.group F r' (Lie.targetMapLinear B.D.f F y + B.Z) at h
  rw [map_add, DiagramLeviShiftProof.adjoint_central hz r'] at h
  exact add_right_cancel h

/-- Every central decomposition induces the given action upstairs. -/
theorem extend_act (l : RationalLifts.Decomposition (p := p) (n := B.n) B.D.f)
    (r : rationalPoints B.n.group) (y : p.lie) :
    letI := A.act
    (extend K p.group (r • y)).val = (l.lifts.lift r).val • (extend K p.group y).val := by
  let := A.act
  apply (diagramLeviCover B.D.f B.D.cover).2.1.1
  have h := GeometricLie.extend_smul K B.n.group r (Lie.targetMapLinear B.D.f F y)
  rw [← A.differential_act r y] at h
  change lieKernelMapLinear B.n.group (Algebra.ofId F K) (Lie.targetMapLinear B.D.f F (r • y)) =
    adjoint B.n.group K (LeviCoverIndexProof.pointExtend F K B.n.group r)
      (lieKernelMapLinear B.n.group (Algebra.ofId F K) (Lie.targetMapLinear B.D.f F y)) at h
  rw [lieKernelMapLinear_targetMapLinear, lieKernelMapLinear_targetMapLinear, l.split r,
    map_mul, Module.End.mul_apply, Lie.adjoint_eq_self_of_mem_scheme_center _ _ (l.central r),
    DiagramLieCoverClass.adjoint_target] at h
  exact h

end Projection
end

namespace PinnedChart
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  (P : B.PinnedChart T₀)

/-- The Levi character for the inverse transporter convention. -/
def weight : rationalPoints B.n.group →* ℂˣ :=
  B.decomposition.lifts.weight P.target.orbit
    (center_isotropy M.pin.isConnectedReductive (extend (SeparableClosure F) M.group X))

theorem factor_inverse (A : B.Projection) (r : rationalPoints B.n.group) (y : M.lie) :
    letI := A.act
    P.target.orbit.rationalFactor (r⁻¹ • y) = (P.weight r : ℂ) * P.target.orbit.rationalFactor y := by
  let := A.act
  exact B.decomposition.lifts.factor_inverse P.target.orbit
    (center_isotropy M.pin.isConnectedReductive (extend (SeparableClosure F) M.group X))
    (fun y => (extend (SeparableClosure F) M.group y).val) (A.extend_act B.decomposition) r y

/-- The character is evaluated at the very transporter used by the refined integral. -/
theorem factor_point (A : B.Projection) (x : B.n.lie) (c : Projection.Indices B x) :
    P.target.orbit.rationalFactor (A.point x c) =
      (P.weight (scOrbitTransporter B.π (lieClassPoint (SeparableClosure F) B.n.group x c.1) c.2) : ℂ) *
        P.target.orbit.rationalFactor (A.pr (lieClassPoint (SeparableClosure F) B.n.group x c.1)) :=
  P.factor_inverse A _ _

end PinnedChart
end Langlands.Endoscopy.Weighted.ShiftedClass
