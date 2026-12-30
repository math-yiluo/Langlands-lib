import Langlands.Stabilization.Local.Weighted.Expansions.AuxiliaryFibre
import Langlands.Endoscopy.GeometricTransfer.AuxiliaryChange

/-! # Change of auxiliary data on the inner fibre -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open scoped _root_.CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y Z V W : StableSpace F}

/-- Restriction and its transpose on stable geometric distributions. -/
structure FibreMaps (A : AuxiliaryFibre Y Z) where
  res : Z.tests.Q →ₗ[ℂ] Y.tests.Q
  push : stableGeom Y →ₗ[ℂ] stableGeom Z
  eval : ∀ p v, Y.tests.eval p (res v) = Z.tests.eval (A.point p) v
  transpose : ∀ δ v, (push δ).val v = δ.val (res v)

/-- The downstairs changes preserve the fibre and the multiplier on the
ambient fibre product restricts to the smaller multiplier. -/
structure FibreChange (A : AuxiliaryFibre Y Z) (B : AuxiliaryFibre V W)
    (L : AuxiliaryChange Y V) (R : AuxiliaryChange Z W) : Prop where
  base : ∀ p, R.c.base (A.base p) = B.base (L.c.base p)
  weight : ∀ p q, L.c.base (Y.E.project p) = V.E.project q →
    R.c.weight (A.j p) (B.j q) = L.c.weight p q

set_option maxHeartbeats 2400000 in
/-- Stable restriction and its transpose are intrinsic in the indicated
charts and commute with compatible changes of auxiliary data. -/
def FibreChangeStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y Z : StableSpace F}
    (A : AuxiliaryFibre Y Z),
    Nonempty (FibreMaps A) ∧ Subsingleton (FibreMaps A) ∧
    ∀ {V W : StableSpace F} (B : AuxiliaryFibre V W)
      (L : AuxiliaryChange Y V) (R : AuxiliaryChange Z W), FibreChange A B L R →
      ∀ (laws : DescentLaws.{0}) (a : FibreMaps A) (b : FibreMaps B),
        (∀ v, L.quotient laws (a.res v) = b.res (R.quotient laws v)) ∧
        ∀ δ, a.push (L.distributions laws δ) = R.distributions laws (b.push δ)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.FibreChangeStatement
