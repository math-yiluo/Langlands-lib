import Langlands.Endoscopy.LieKernel.Comparison

/-! # Weil phases for the invariant half quadratic form -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis Theta
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- A compact open threshold for the Gauss integrals, eighth-root property and
comparison under diagonalization and isometry of the phase. -/
def WeilStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ),
    let phase := fun x => ψ.complex (P.pairing.form x x / 2)
    IsCharacterOfSecondDegree phase ∧
    secondDegreeBicharacter phase = UnitConjugation.pairingCharacter ψ P.pairing.form ∧
    ‖P.gamma‖ = 1 ∧ P.gamma ^ 8 = 1 ∧
    (∃ M : AddSubgroup (Space G), IsCompact (M : Set (Space G)) ∧ IsOpen (M : Set (Space G)) ∧
      ∀ L : AddSubgroup (Space G), IsCompact (L : Set (Space G)) → IsOpen (L : Set (Space G)) →
      M ≤ L → (∫ x in (L : Set (Space G)), phase x ∂P.dx) = P.gamma ∧
        ∀ dV : Measure (Space G), dV.IsAddHaarMeasure →
          let I := ∫ x in (L : Set (Space G)), phase x ∂dV
          I ≠ 0 ∧ P.gamma = I / (‖I‖ : ℂ)) ∧
    (∀ (n : ℕ) (v : Module.Basis (Fin n) F (Space G)),
      (∀ i j, i ≠ j → P.pairing.form (v i) (v j) = 0) →
      P.gamma = ∏ i, weilIndex (fun t : F => ψ.complex (P.pairing.form (v i) (v i) * t ^ 2 / 2))) ∧
    (∀ (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
      [LocallyOfFiniteType H.X.hom] (ψ' : UnitaryAdditiveCharacter F) (Q : Kernel H ψ')
      (e : Space G ≃ₗ[F] Space H),
      (∀ x, ψ'.complex (Q.pairing.form (e x) (e x) / 2) = phase x) → Q.gamma = P.gamma)

end Langlands.Endoscopy.LieKernel
