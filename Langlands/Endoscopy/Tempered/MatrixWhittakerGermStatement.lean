import Langlands.Endoscopy.Tempered.GermFiltrationStatement
import Langlands.Endoscopy.Tempered.MatrixGermPatchStatement
import Langlands.Endoscopy.Tempered.GermChartHaarStatement

/-! # Normalizing an ordinary germ for matrix Whittaker filtrations -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix Generic MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open NormedSpace Filter Whittaker
open scoped NNReal Matrix.Norms.Elementwise

universe i v o k

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
/-- Normalize the group measure, Fourier measure and all regular terms of a
finite orbit expansion simultaneously. Every compatible Whittaker filtration
then gives tests for that expansion and the usual indicator under the
multiplicity bound. -/
def MatrixWhittakerGermStatement : Prop :=
  ∀ {F E ι B : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [CharZero F] [NontriviallyNormedField E] [NormedAlgebra F E]
    [FiniteDimensional F E] [IsUltrametricDist E] [Fintype ι] [DecidableEq ι] [Fintype B]
    {H : Subgroup (Matrix ι ι E)ˣ} {Z : Submodule F (Matrix ι ι E)} [MulAction H Z]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [ContinuousSMul H Z] [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace (B → F)] [BorelSpace (B → F)]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {ψ : UnitaryAdditiveCharacter F} {I : Type i} {π : CharacterFamily.{0,i,v} G I}
    {O : Type o} [Fintype O] (A : GermModel.{0,i,v,o,k} ψ μ π O)
    {m : ℕ} (f : A.Y → Fin m → F)
    (b : G ≃ₜ* H) (L : A.Y ≃L[F] Z) (db : Measure (B → F)) [db.IsAddHaarMeasure]
    (e : OpenPartialHomeomorph Z H) (β : LinearMap.BilinForm F Z) (t : E →ₗ[F] F)
    (d : Z → Z →ₗ[F] Z) (C : Z → (B → F) →L[F] Z),
    letI : IsModuleTopology F Z := isModuleTopologyOfFiniteDimensional
    let X := fun r => L (A.x r)
    A.OrbitFiber f → (∀ g : G, ∀ y, L (g • y) = b g • L y) →
    (∀ y z, A.β y z = β (L y) (L z)) → (∀ᶠ y in 𝓝 (0 : A.Y), b (A.e y) = e (L y)) →
    0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = exp z.val) →
    (∀ (g : H) (y : Z), (g • y).val = g.val.val * y.val * (g⁻¹).val.val) →
    (∀ y z, β y z = t (trace (y.val * z.val))) →
    (∀ y z, (d y z).val = y.val * z.val - z.val * y.val) →
    (∀ r, Function.Injective (C (X r)) ∧ ∀ z : Z, Commute z.val (X r).val ↔ z ∈ (C (X r)).range) →
    ∃ (c l : ℝ≥0) (_ : 0 < c) (_ : 0 < l) (_ : (c • μ).IsHaarMeasure)
      (_ : (c • μ).IsMulRightInvariant) (_ : ((c • μ).map b).IsHaarMeasure)
      (ν : AdditiveHaarMeasure A.Y) (dZ : AdditiveHaarMeasure Z)
      (N : O → OrbitTerm ((c • μ).map b) Z) (a : O → ℝ≥0),
      let D : CharacterGerm.{i,0,o,k} I A.Y O :=
        { A.D with regular := fun r => (a r : ℂ) • A.D.regular r,
                   coeff := fun j r => ((c : ℂ) / (l : ℂ)) * A.D.coeff j r / (a r : ℂ),
                   lowerCoeff := fun j r => ((c : ℂ) / (l : ℂ)) * A.D.lowerCoeff j r }
      ∃ (hg : D.AtOne (c • μ) π A.e (pairingFourierSB ψ A.symm A.nondeg ν))
        (hr : ∀ r, SquareHomogeneous F (D.regular r) D.dim),
      let A' : GermModel.{0,i,v,o,k} ψ (c • μ) π O :=
        { A with dY := ν, D := D, germ := hg, reg := hr }
      ν.measure = l • A.dY.measure ∧ ν.measure = pairingSelfDualMeasure ψ A.β ∧
      ν.measure.map L = dZ.measure ∧ dZ.measure = pairingSelfDualMeasure ψ β ∧
      A'.OrbitFiber f ∧
      (∀ r, a r ≠ 0 ∧ (N r).x = X r ∧ (N r).weight = 1) ∧
      (∀ r φ, (N r).integral φ = D.regular r (Hecke.TestFunction.pullback L.toHomeomorph φ)) ∧
      (∀ r, ∃ M : AddSubgroup Z, IsOpen (M : Set Z) ∧ IsCompact (M : Set Z) ∧
        (∀ y, (∀ z ∈ M, ψ.complex (β z (d (X r) y)) = 1) ↔
          y ∈ M ⊔ (LinearMap.ker (d (X r))).toAddSubgroup) ∧
        let q := (dZ.measure.real (M : Set Z) : ℂ) / (db.real ((C (X r)) ⁻¹' (M : Set Z)) : ℂ)
        q ≠ 0 ∧ (N r).FrameMass e (C (X r)) db q) ∧
      ∀ (r : O) (U : Subgroup G) (χ : U →* ℂˣ) (V : Subgroup H) (ξ : V →* ℂˣ),
        IsNilpotent (X r).val → Module.finrank F (LinearMap.range (d (X r))) = D.dim →
        (∀ g, b g ∈ V ↔ g ∈ U) → (∀ (u : U) (v : V), b u = v → χ u = ξ v) →
        PolarFiltration.{0,0} ((c • μ).map b) V ξ ψ β dZ e (X r) (d (X r)) →
        WhittakerLattices.{0,0,0,0} (c • μ) U χ ψ A.symm A.nondeg ν A.e (A.x r) (D.regular r) D.dim ∧
        ((∀ j, ∀ Ω ℓ : functionals U χ (π.rep j), Ω.val ≠ 0 → ∃ z : ℂ, ℓ = z • Ω) →
          ∀ j, D.coeff j r = indicator (Nontrivial (functionals U χ (π.rep j))))

end Langlands.Endoscopy.Tempered
