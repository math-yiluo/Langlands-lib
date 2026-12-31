import Langlands.Endoscopy.Tempered.OrdinarySliceMassStatement
import Langlands.Endoscopy.Tempered.KernelRowCoordinatesStatement
import Langlands.Endoscopy.Tempered.ClassicalIncidentChoiceStatement

/-! # The incident orbit and regular slices in kernel coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel NormedSpace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped NNReal _root_.Topology Matrix.Norms.Elementwise

universe i o k

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
/-- For a full regular row in a matrix invariant fiber, compute the intrinsic
Cartan masses and select the incident index for each normalized regular
nilpotent orbital distribution. -/
def MatrixKernelSlicesStatement : Prop :=
  ∀ {F E Idx B : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [CharZero F] [NontriviallyNormedField E] [NormedAlgebra F E]
    [FiniteDimensional F E] [Fintype Idx] [DecidableEq Idx] [Fintype B]
    {H : Subgroup (Matrix Idx Idx E)ˣ} {Z : Submodule F (Matrix Idx Idx E)} [MulAction H Z]
    {R : Z → Prop} {β₀ : LinearMap.BilinForm F Z} {χ : Z → B → F} {dim : ℕ},
    MatrixIncidentData.{i,o,k} H Z R β₀ χ dim →
    ∃ (d : Z → Z →ₗ[F] Z) (C : Z → (B → F) →L[F] Z),
      (∀ y z, (d y z).val = y.val * z.val - z.val * y.val) ∧
      (∀ x, R x → Function.Injective (C x) ∧ ∀ z : Z, Commute z.val x.val ↔ z ∈ (C x).range) ∧
      ∀ [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Z] [BorelSpace Z]
        {G : GroupScheme (Spec (CommRingCat.of F))}
        [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F}
        (P : Kernel G ψ) (A : OrbitRow P.dg.val (Space G))
        (b : rationalPoints G ≃ₜ* H) (L : Space G ≃L[F] Z) (c : Fˣ)
        (u : Space G → rationalPoints G) (e : OpenPartialHomeomorph Z H) (t : B → F),
        let β := (c : F) • β₀
        let X := fun j => (A.term j).x
        (∀ g : rationalPoints G, ∀ y, L (g • y) = b g • L y) →
        (∀ y z, (L ⁅y, z⁆).val = (L y).val * (L z).val - (L z).val * (L y).val) →
        (∀ y z, β (L y) (L z) = P.pairing.form y z) → (∀ y, b (u y) = e (L y)) →
        0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = exp z.val) →
        (∀ j, Regular G (X j)) → (∀ j l, ∀ g : rationalPoints G, g • X j = X l → j = l) →
        (∀ j, ∃ p : Polynomial F, p.Separable ∧ Polynomial.aeval (L (X j)).val p = 0) →
        0 < A.count → (∀ j, χ (L (X j)) = t) →
        (∀ y, χ y = t → ∃ j, ∃ g : H, g⁻¹ • L (X j) = y) →
        ∃ a : Fin A.count → ℝ≥0, (∀ j, lieDiscriminant F (X j) ≠ 0) ∧
          (∀ j, a j ≠ 0 ∧ (A.term j).FrameMass u (Cartan G (X j)).subtype (P.dZ (X j)) (a j : ℂ)) ∧
          ∀ [MeasurableSpace (B → F)] [BorelSpace (B → F)] (db : Measure (B → F))
            [db.IsAddHaarMeasure] (s : Fˣ) {I : Type i} {O : Type o}
            (D : CharacterGerm.{i,0,o,k} I (Space G) O) (Y : O → Space G)
            (N : O → OrbitTerm (P.dg.val.map b) Z),
            let dy := pairingSelfDualMeasure ψ β
            (∀ r, (N r).x = L (Y r)) → (∀ r, R (L (Y r))) →
            (∀ r φ, (N r).integral φ = D.regular r (Hecke.TestFunction.pullback L.toHomeomorph φ)) →
            (∀ r l, ∀ g : rationalPoints G, g • Y r = Y l → r = l) →
            ‖(s : F)‖ < 1 → D.dim = dim →
            (∀ r, ∃ M : AddSubgroup Z, IsOpen (M : Set Z) ∧ IsCompact (M : Set Z) ∧
              (∀ y, (∀ z ∈ M, ψ.complex (β z (d (L (Y r)) y)) = 1) ↔
                y ∈ M ⊔ (LinearMap.ker (d (L (Y r)))).toAddSubgroup) ∧
              let q := (dy.real (M : Set Z) : ℂ) / (db.real ((C (L (Y r))) ⁻¹' (M : Set Z)) : ℂ)
              q ≠ 0 ∧ (N r).FrameMass e (C (L (Y r))) db q) →
            ∃ J : O → Fin A.count,
              (∀ r j, Y r ∈ closure (Set.range (fun p : ℕ × rationalPoints G =>
                (s ^ 2) ^ p.1 • (p.2⁻¹ • X j))) ↔ j = J r) ∧
              KernelRows.MassSlices P A u D s J (fun j => (a j : ℂ))

end Langlands.Endoscopy.Tempered
