import Langlands.Stabilization.Singular.GoodReduction

/-! # Stable integral conjugacy and the cohomology kernel -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Singular
open GroupScheme GaloisPointComparison Endoscopy.Weighted
set_option autoImplicit false
universe u

/-- A geometric conjugator with Galois-stable coset modulo the specified
subgroup. For the connected centralizer this expresses stable conjugacy. -/
def StableViaNeutral {F : Type u} [Field F]
    {D G : GroupScheme (Spec (CommRingCat.of F))} (i : D ⟶ G)
    (g y : rationalPoints G) : Prop :=
  let A := CommAlgCat.of F (SeparableClosure F)
  let j := D.affinePointsTarget i A
  let r := (GaloisPoint.extend F (SeparableClosure F) G).comp
    (rationalCoeffEquiv F G).toMonoidHom
  ∃ a : G.affinePoints A, a⁻¹ * r g * a = r y ∧
    ∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, (σ • a) * a⁻¹ ∈ j.range

/-- Proposition 7.1 on cochains and conjugacy, with the rational transporter
factorization used to compute the hyperspecial orbital integral in §7.3. -/
def IntegralConjugacyStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    ∀ g : rationalPoints G, IsGoodIntegralPoint M g →
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G),
    IsConnectedReductive D → IsClosedSubgroup i → IsNeutralRepresentative (G.pointCentralizer g) i →
    let A := CommAlgCat.of F (SeparableClosure F)
    let j := D.affinePointsTarget i A
    let r := (GaloisPoint.extend F (SeparableClosure F) G).comp
      (rationalCoeffEquiv F G).toMonoidHom
    let K := M.integralPoints
    (∀ b : (SeparableClosure F ≃ₐ[F] SeparableClosure F) → D.affinePoints A,
      (∃ z : G.affinePoints A, z * r g = r g * z ∧ ∀ σ, j (b σ) = z⁻¹ * (σ • z)) ↔
      ∃ d : D.affinePoints A, ∀ σ, b σ = d⁻¹ * (σ • d)) ∧
    (∀ y : rationalPoints G, StableViaNeutral i g y → ∀ x : rationalPoints G,
      x⁻¹ * y * x ∈ K → ∃ k ∈ K, k⁻¹ * g * k = x⁻¹ * y * x) ∧
    (∀ x : rationalPoints G, x⁻¹ * g * x ∈ K ↔
      ∃ d : rationalPoints D, ∃ k ∈ K, x = rationalPoints.map i d * k)

end Langlands.Stabilization.Singular
