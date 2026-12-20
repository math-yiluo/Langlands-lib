import Langlands.Endoscopy.Weighted.IntegralFixed
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent
import Langlands.GroupScheme.GaloisCocycle

/-! # Geometric transporters with an unramified integral defect -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison LocalGalois.Separable CharZeroLocalField

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The maximal unramified integral subgroup inside the geometric points. -/
def unramifiedUnit (M : IntegralModel ↥𝒪[F] F G) :
    Subgroup (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) :=
  M.baseChangeUnramified.integralPoints.map
    ((G.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).comp
      (baseChangeCoeffEquiv F (inertiaFixedField F) G).toMonoidHom)

/-- The neutral fixed group cuts out the unramified integral subgroup of
its model. Every geometric transporter with unramified integral defect
is a product of a geometric neutral fixed point and an integral point. -/
def GeometricFixedCosetStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    ∀ (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    ∀ (α : Aut G) (m : ℕ), 0 < m → (residueChar F).Coprime m → α ^ m = 1 →
    (∃ f : M.Hom M α.asIso.hom, IsIso f.hom) →
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G), IsConnectedFixed α i →
    ∀ (N : IntegralModel ↥𝒪[F] F D) (e : N.Hom M i),
    IsReductive N.group → IsClosedSubgroup e.hom →
    let A := CommAlgCat.of F (SeparableClosure F)
    let j := D.affinePointsTarget i A
    let τ := G.affinePointsTarget α.asIso.hom A
    unramifiedUnit N = (unramifiedUnit M).comap j ∧
    ∀ x : G.affinePoints A, x⁻¹ * τ x ∈ unramifiedUnit M →
      ∃ d : D.affinePoints A, ∃ k ∈ unramifiedUnit M, x = j d * k

end Langlands.Endoscopy.Weighted
