import Langlands.Endoscopy.Weighted.GeometricFixedCoset

/-! # Rational integral transport for a tame automorphism -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Singular
open GroupScheme GaloisPointComparison CharZeroLocalField Endoscopy.Weighted
set_option autoImplicit false
universe u

/-- For an automorphism of order prime to the residue characteristic, an
unramified integral defect gives a rational integral representative modulo
the neutral fixed group exactly when the coset is Galois stable. -/
def TameTransportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    ∀ (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    ∀ (α : Aut G) (m : ℕ), 0 < m → (residueChar F).Coprime m → α ^ m = 1 →
    (∃ f : M.Hom M α.asIso.hom, IsIso f.hom) →
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G),
    IsConnectedFixed α i → IsConnectedReductive D → IsClosedSubgroup i →
    let A := CommAlgCat.of F (SeparableClosure F)
    let j := D.affinePointsTarget i A
    let r := (GaloisPoint.extend F (SeparableClosure F) G).comp
      (rationalCoeffEquiv F G).toMonoidHom
    (∃ (N : IntegralModel ↥𝒪[F] F D) (e : N.Hom M i),
      IsReductive N.group ∧ IsClosedSubgroup e.hom ∧
      N.integralPoints = M.integralPoints.comap (rationalPoints.map i) ∧
      unramifiedUnit N = (unramifiedUnit M).comap j) ∧
    ∀ x : G.affinePoints A, x⁻¹ * G.affinePointsTarget α.asIso.hom A x ∈ unramifiedUnit M →
      ((∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, (σ • x) * x⁻¹ ∈ j.range) ↔
        ∃ d : D.affinePoints A, ∃ k ∈ M.integralPoints, x = j d * r k)

end Langlands.Stabilization.Singular
