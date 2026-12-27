import Langlands.GroupScheme.CentralIsogeny.GeometricSemisimpleKernel
import Langlands.Endoscopy.Weighted.PrimeToFixed

/-! # Detecting the neutral subgroup after field extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open GroupScheme Endoscopy.Weighted
set_option autoImplicit false
universe u

/-- In characteristic zero two closed subgroups with the same tangent
subspace after field extension have the same neutral representatives. -/
def NeutralTangentStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [CharZero k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (Z W : SubgroupFunctor G)
    (C Q : GroupScheme (Spec (CommRingCat.of k))) (c : C ⟶ G) (q : Q ⟶ G),
    Z.IsRepresentedBy c → IsClosedSubgroup c → W.IsRepresentedBy q → IsClosedSubgroup q →
    let b := algebraBaseMap k K
    letI : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom := by
      change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
      infer_instance
    (Z.baseChange b).lie K = (W.baseChange b).lie K →
    Z.lie k = W.lie k ∧
    ∀ (D : GroupScheme (Spec (CommRingCat.of k))) [Smooth D.X.hom]
      (i : D ⟶ G), IsClosedSubgroup i →
      (IsNeutralRepresentative Z i ↔ IsNeutralRepresentative W i)

end Langlands.Stabilization.Singular
