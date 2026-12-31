import Langlands.Endoscopy.Transfer.UnitLemma.StableUnitSum
import Langlands.Endoscopy.Weighted.DiagramEpsilonTorus
import Langlands.Endoscopy.Weighted.DiagramGeometricExp

/-! # The chart for stable unit descent over the connected centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme Weighted RationalLie CharZeroLocalField
open Langlands.AlgebraicGeometry.PointTopology
open scoped GeometricLie

/-- Verify the geometric hypotheses for the stable sum in Waldspurger §5.4,
starting with the prime-to-`p` and topologically unipotent coordinates. -/
def StableChartStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {H : GroupScheme (Spec (CommRingCat.of F))} (hH : IsConnectedReductive H)
    (M : IntegralModel ↥𝒪[F] F H), IsReductive M.group →
    letI : IsAffineHom H.X.hom := hH.isAffineHom
    letI : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
    letI : TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X
    WaldspurgerGroupBound F H →
    let A := CommAlgCat.of F (SeparableClosure F)
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    let p := residueChar F
    ∀ ε ∈ unramifiedUnit M, DiagramTorsion p ε →
    let z := fun σ : Γ => (σ • ε) * ε⁻¹
    (∀ σ, z σ ∈ Subgroup.center _) →
    ∃ α : Aut H, (∀ x, H.affinePointsTarget α.asIso.hom A x = ε * x * ε⁻¹) ∧
      (∃ D, ∃ i : D ⟶ H, IsConnectedFixed α i) ∧
      ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ H), IsConnectedFixed α i →
      ∃ hD : IsConnectedReductive D, ∃ N : IntegralModel ↥𝒪[F] F D, IsIntersectedModel i N M ∧
        letI : IsAffineHom D.X.hom := hD.isAffineHom
        letI : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
        letI : TopologicalSpace (rationalPoints D) := rationalPointTopology F D.X
        let j := D.affinePointsTarget i A
        let r := twistRationalMap F H
        let s := twistRationalMap F D
        let f := rationalPoints.map i
        let C := fun w => ε * j (s w)
        WaldspurgerGroupBound F D ∧ IsClosedEmbedding f ∧
        ∀ v : rationalPoints D, IsTopUnipotent p v →
          Subgroup.centralizer ({C v} : Set _) ≤ j.range →
          ∃ (Y : Space D) (g : Space D → rationalPoints D), IsTopNilpotent D Y ∧ g Y = v ∧
          let e := fun X => (GeometricLie.extend (SeparableClosure F) D X).val
          let S := {X : Space D | ∃ a : D.affinePoints A, a⁻¹ • e Y = e X}
          let B := {b ∈ unramifiedUnit M | (∀ σ : Γ, σ • b = z σ * b) ∧ ∃ x, x⁻¹ * C v * x = b}
          (∀ X ∈ S, IsTopNilpotent D X ∧ IsLieExponential D X (g X)) ∧
          StableUnitChart r f M.integralPoints (unramifiedUnit M) B S (lattice N) (C ∘ g)

end Langlands.Endoscopy.Transfer.UnitLemma
