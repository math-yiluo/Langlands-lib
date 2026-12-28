import Langlands.Endoscopy.Generic.OrdinaryAssembly

/-! # An ordinary Cartan atlas from matching and stable conjugacy -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory WeylRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- On each measured linear matching graph the factor is bounded and its
extension by zero from the open domain is measurable. -/
def GraphWeights {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (Q : Kernel H ψ) (L : Cartans G) (E : Cartans H) : Prop :=
  ∀ i j (e : Cartan G (L.point i) ≃ₗ[F] Cartan H (E.point j)) (U : Set (Cartan G (L.point i))),
    IsOpen U → MeasurePreserving e (P.dZ (L.point i)) (Q.dZ (E.point j)) →
    (∀ v ∈ U, (e v).val ∈ D.rows ∧ D.image (e v).val v.val) →
    Measurable (U.indicator (fun v => D.Δ (e v).val v.val)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ U, ‖D.Δ (e v).val v.val‖ ≤ M

/-- Construct both finite covers with a common parameter measure from the
ordinary geometry, open conull rows on the target Cartans and graph weights. -/
def OrdinaryCoverStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ) (L : Cartans G) (E : Cartans H),
    C.CarriesRoots → OrdinaryGeometry C D → C.Compatible P R Q → OrdinaryComparison K D P Q →
    (∀ j, IsOpen {v : Cartan H (E.point j) | v.val ∈ D.rows} ∧
      ∀ᵐ v : Cartan H (E.point j) ∂Q.dZ (E.point j), v.val ∈ D.rows) →
    GraphWeights D P Q L E →
    ∃ (Ω : Type) (_ : TopologicalSpace Ω) (_ : MeasurableSpace Ω) (_ : OpensMeasurableSpace Ω)
      (m : Measure Ω) (p : Ω → OrdinaryRow K D) (A : Charts P L m) (B : Charts Q E m),
      Continuous (fun w => (p w).y) ∧ OrdinaryAtlas p A B ∧
      ∀ i j, IsOpen (B.chart i j).region ∧ ContinuousOn (B.chart i j).param (B.chart i j).region

end Langlands.Endoscopy.Generic
