import Langlands.Endoscopy.Tempered.NormalizedKernelGermStatement
import Langlands.Endoscopy.Tempered.OrbitFramePatchStatement
import Langlands.Endoscopy.Tempered.OrbitPatchCoordinatesStatement
import Langlands.Endoscopy.Generic.GermTest

/-! # A common normalization for regular germ terms and Whittaker cells -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix Generic MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open NormedSpace Filter MulAction
open scoped NNReal Matrix.Norms.Elementwise

universe i v o k

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
/-- Normalize the regular terms of one local character expansion by their matrix
frames. For a chart with self-dual volume the very same terms give unit patches
on all admissible lattices, in the original coordinates of the expansion. -/
def MatrixGermPatchStatement : Prop :=
  ∀ {F E ι B : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [CharZero F] [NontriviallyNormedField E] [NormedAlgebra F E]
    [FiniteDimensional F E] [IsUltrametricDist E] [Fintype ι] [DecidableEq ι] [Fintype B]
    {H : Subgroup (Matrix ι ι E)ˣ} {Z : Submodule F (Matrix ι ι E)} [MulAction H Z]
    [LocallyCompactSpace H] [SecondCountableTopology H] [ContinuousSMul H Z]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace (B → F)] [BorelSpace (B → F)]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {ψ : UnitaryAdditiveCharacter F} {I : Type i} {π : CharacterFamily.{0,i,v} G I}
    {O : Type o} [Fintype O] (A : GermModel.{0,i,v,o,k} ψ μ π O)
    (b : G ≃ₜ* H) (L : A.Y ≃L[F] Z) (db : Measure (B → F)) [db.IsAddHaarMeasure]
    (e : OpenPartialHomeomorph Z H) (β : LinearMap.BilinForm F Z) (t : E →ₗ[F] F)
    (d : Z → Z →ₗ[F] Z) (C : Z → (B → F) →L[F] Z),
    let dy := pairingSelfDualMeasure ψ β
    let X := fun r => L (A.x r)
    (∀ g : G, ∀ y, L (g • y) = b g • L y) → (∀ y z, A.β y z = β (L y) (L z)) →
    0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = exp z.val) →
    (∃ V ∈ 𝓝 (0 : Z), ∀ U ⊆ V, IsOpen U → IsCompact U → (μ.map b).real (e '' U) = dy.real U) →
    (∀ (g : H) (y : Z), (g • y).val = g.val.val * y.val * (g⁻¹).val.val) →
    (∀ y z, β y z = t (trace (y.val * z.val))) →
    (∀ y z, (d y z).val = y.val * z.val - z.val * y.val) →
    (∀ r, Function.Injective (C (X r)) ∧ ∀ z : Z, Commute z.val (X r).val ↔ z ∈ (C (X r)).range) →
    (∀ r, QuotientOrbital μ (A.x r) (A.D.regular r)) →
    ∃ (N : O → OrbitTerm (μ.map b) Z) (a : O → ℝ≥0),
      let D : CharacterGerm.{i,0,o,k} I A.Y O :=
        { A.D with regular := fun r => (a r : ℂ) • A.D.regular r,
                   coeff := fun j r => A.D.coeff j r / (a r : ℂ) }
      ∃ (hg : D.AtOne μ π A.e (pairingFourierSB ψ A.symm A.nondeg A.dY))
        (hr : ∀ r, SquareHomogeneous F (D.regular r) D.dim),
      let A' : GermModel.{0,i,v,o,k} ψ μ π O := { A with D := D, germ := hg, reg := hr }
      (∀ r, a r ≠ 0 ∧ (N r).x = X r ∧ (N r).weight = 1) ∧
      (∀ r φ, (N r).integral φ = A'.D.regular r (Hecke.TestFunction.pullback L.toHomeomorph φ)) ∧
      (∀ r, ∃ M : AddSubgroup Z, IsOpen (M : Set Z) ∧ IsCompact (M : Set Z) ∧
        (∀ y, (∀ z ∈ M, ψ.complex (β z (d (X r) y)) = 1) ↔
          y ∈ M ⊔ (LinearMap.ker (d (X r))).toAddSubgroup) ∧
        let q := (dy.real (M : Set Z) : ℂ) / (db.real ((C (X r)) ⁻¹' (M : Set Z)) : ℂ)
        q ≠ 0 ∧ (N r).FrameMass e (C (X r)) db q) ∧
      (∀ j r φ, A'.D.coeff j r * A'.D.regular r φ = A.D.coeff j r * A.D.regular r φ) ∧
      (∀ r, QuotientOrbital μ (A.x r) (A'.D.regular r)) ∧
      (∀ (r : O) (M : AddSubgroup A.Y) (P : AddSubgroup Z) (s : ℕ → Fˣ),
        (∀ y, L y ∈ P ↔ y ∈ M) → IsOpen (P : Set Z) → IsCompact (P : Set Z) →
        (∀ y, (∀ z ∈ P, ψ.complex (β z (d (X r) y)) = 1) ↔
          y ∈ P ⊔ (LinearMap.ker (d (X r))).toAddSubgroup) →
        IsNilpotent (X r).val → (∃ u : Z → H, u (X r) = 1 ∧ ContinuousAt u (X r) ∧
          ∀ᶠ y in 𝓝 (X r), y ∈ orbit H (X r) → u y • X r = y) →
        Module.finrank F (LinearMap.range (d (X r))) = A.D.dim →
        Tendsto (fun n => (s n : F)) atTop (𝓝 0) →
        OrbitPatch G (A.x r) (A'.D.regular r) A'.D.dim (fun n => dilationRadius (s n))
          (fun n => {y | y - A.x r ∈ scaledSubgroup
            ((isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg).annihilator (M : Set A.Y))
            (s n)})) ∧
      letI := t2Space_of_finiteDimensional F A.Y
      (∀ r, (A'.D.regular r).support = (A.D.regular r).support) ∧
      ∀ [ContinuousConstSMul G A.Y] (S : Set A.Y), A.D.FiniteCone G S → A'.D.FiniteCone G S

end Langlands.Endoscopy.Tempered
