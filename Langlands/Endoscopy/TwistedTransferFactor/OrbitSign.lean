import Langlands.Endoscopy.TransferFactor.ADataChangeEvaluation

/-! # Signs of an inversion cocycle under local duality -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor LocalDuality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The quadratic sign on the field of an unordered root pair, expressed by
membership in the norm group for a symmetric root. -/
def rootSign {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
    (ρ : Representation ℤ (K ≃ₐ[F] K) X) (x : X) (b : Kˣ) : ℂˣ :=
  if IsRootNorm ρ x b then 1 else -1

/-- Symmetric orbits on which the dual point is nontrivial give the signs in
Tate–Nakayama duality. There is no choice of auxiliary characters. -/
def OrbitSignStatement : Prop :=
  ∀ {F K X : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup X]
    {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R : Finset X}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (g : ADataChange.Gauge ρ R)
    (D : ADataChange.Family ρ R T) (ho : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K))),
    IsTorus T.toGrp → ∀ κ : fixedDual (torusAction F K T),
    (∀ x ∈ R, D.b x ∈ pmRootFieldUnits ρ x) ∧
      HasTorusValue F K T κ (D.changeClass g ho)
        (∏ O ∈ (orbits ρ R).filter (fun O => IsSymmetric ρ O.out ∧
          κ.val (ofAdd (D.y O.out)) = -1), rootSign ρ O.out (D.b O.out))

end Langlands.Endoscopy.TwistedTransferFactor
