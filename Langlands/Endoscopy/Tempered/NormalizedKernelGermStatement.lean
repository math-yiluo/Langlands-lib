import Langlands.Endoscopy.Tempered.MatrixOrbitNormalizationStatement
import Langlands.Endoscopy.Tempered.EquivariantRowStatement
import Langlands.Endoscopy.Tempered.OrbitalLimitStatement

/-! # A character germ with normalized regular terms in matrix coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix Generic MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation NormedSpace
open scoped NNReal Matrix.Norms.Elementwise

universe i o k

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 10000 in
/-- Normalize all regular orbital distributions of a character germ in
matrix coordinates. Divide the coefficients by the same constants, leaving
each term of the expansion unchanged. -/
def NormalizedKernelGermStatement : Prop :=
  ∀ {F E ι B : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [CharZero F] [NontriviallyNormedField E] [NormedAlgebra F E]
    [FiniteDimensional F E] [IsUltrametricDist E] [Fintype ι] [DecidableEq ι] [Fintype B]
    {H : Subgroup (Matrix ι ι E)ˣ} {Z : Submodule F (Matrix ι ι E)} [MulAction H Z]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace (B → F)] [BorelSpace (B → F)]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MulAction G Y]
    (b : G ≃ₜ* H) (L : Y ≃L[F] Z) (db : Measure (B → F)) [db.IsAddHaarMeasure]
    (e : OpenPartialHomeomorph Z H) (ψ : UnitaryAdditiveCharacter F)
    (β : LinearMap.BilinForm F Z) (t : E →ₗ[F] F) (d : Z → Z →ₗ[F] Z) (C : Z → (B → F) →L[F] Z)
    {I : Type i} {O : Type o} (D : CharacterGerm.{i,0,o,k} I Y O) (x : O → Y),
    let dy := pairingSelfDualMeasure ψ β
    let X := fun r => L (x r)
    (∀ g : G, ∀ y, L (g • y) = b g • L y) →
    0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = exp z.val) →
    (∀ (g : H) (y : Z), (g • y).val = g.val.val * y.val * (g⁻¹).val.val) →
    (∀ y z, β y z = t (trace (y.val * z.val))) → (∀ y, (∀ z, β y z = 0) → y = 0) →
    (∀ y z, (d y z).val = y.val * z.val - z.val * y.val) →
    (∀ r, Function.Injective (C (X r)) ∧ ∀ z : Z, Commute z.val (X r).val ↔ z ∈ (C (X r)).range) →
    (∀ r, QuotientOrbital μ (x r) (D.regular r)) →
    ∃ (N : O → OrbitTerm (μ.map b) Z) (a : O → ℝ≥0),
      let D' : CharacterGerm.{i,0,o,k} I Y O :=
        { D with regular := fun r => (a r : ℂ) • D.regular r,
                 coeff := fun j r => D.coeff j r / (a r : ℂ) }
      (∀ r, a r ≠ 0 ∧ (N r).x = X r ∧ (N r).weight = 1) ∧
      (∀ r φ, (N r).integral φ = D'.regular r (Hecke.TestFunction.pullback L.toHomeomorph φ)) ∧
      (∀ r, ∃ M : AddSubgroup Z, IsOpen (M : Set Z) ∧ IsCompact (M : Set Z) ∧
        (∀ y, (∀ z ∈ M, ψ.complex (β z (d (X r) y)) = 1) ↔
          y ∈ M ⊔ (LinearMap.ker (d (X r))).toAddSubgroup) ∧
        let q := (dy.real (M : Set Z) : ℂ) / (db.real ((C (X r)) ⁻¹' (M : Set Z)) : ℂ)
        q ≠ 0 ∧ (N r).FrameMass e (C (X r)) db q) ∧
      (∀ j r φ, D'.coeff j r * D'.regular r φ = D.coeff j r * D.regular r φ) ∧
      (∀ r, QuotientOrbital μ (x r) (D'.regular r)) ∧
      (∀ r, SquareHomogeneous F (D.regular r) D.dim → SquareHomogeneous F (D'.regular r) D'.dim) ∧
      letI := t2Space_of_finiteDimensional F Y
      (∀ r, (D'.regular r).support = (D.regular r).support) ∧
      ∀ [ContinuousConstSMul G Y] (S : Set Y), D.FiniteCone G S → D'.FiniteCone G S

end Langlands.Endoscopy.Tempered
