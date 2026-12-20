import Langlands.Endoscopy.Weighted.GeometricFixedCoset

/-! # Prime-to-residue-characteristic torsion in the geometric center -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u

/-- Prime-to-residue-characteristic torsion in the geometric center
belongs to the unramified integral subgroup of every reductive model. -/
def UnramifiedCentralTorsionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    ∀ (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    ∀ z ∈ Subgroup.center (G.affinePoints (CommAlgCat.of F (SeparableClosure F))),
    ∀ r : ℕ, 0 < r → (residueChar F).Coprime r → z ^ r = 1 → z ∈ unramifiedUnit M

end Langlands.Endoscopy.Weighted
