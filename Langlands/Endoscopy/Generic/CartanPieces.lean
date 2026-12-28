import Langlands.Endoscopy.Generic.OrbitPieces
import Langlands.Endoscopy.LieKernel.Analysis

/-! # Measurable selection of rational representatives on Cartans -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u o

/-- Finite continuous parametrizations on a system of Cartans yield continuous
rational orbit transversals on measurable pieces of the parameter space. -/
def CartanPiecesStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (L : Cartans G), P.IsKernel →
    ∀ {Ω : Type o} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
      (A : Ω → Set (Space G)) (i₀ : Fin L.n) (x : Ω → Cartan G (L.point i₀)),
      Continuous x → (∀ w, (x w).val ∈ A w) →
      (∀ w z, z ∈ A w → Regular G z) →
      (∀ w z, z ∈ A w → ∀ g : rationalPoints G, g • z ∈ A w) →
      (∀ w, Nonempty (Orbits G (A w))) →
      (∀ i, ∃ (n : ℕ) (f : Fin n → Ω → Cartan G (L.point i)) (U : Fin n → Set Ω),
        (∀ j, Continuous (f j) ∧ MeasurableSet (U j)) ∧
        ∀ w (v : Cartan G (L.point i)), v.val ∈ A w ↔ ∃ j, w ∈ U j ∧ f j w = v) →
      OrbitPieces (rationalPoints G) A (fun w => (x w).val)

end Langlands.Endoscopy.Generic
