import Langlands.Endoscopy.Tempered.ClassicalMatrixWeilStatement
import Langlands.Endoscopy.Tempered.TorusSpectrumStatement
import Langlands.Endoscopy.Tempered.RegularRayStatement

/-! # From splitting to Whittaker weights along a regular ray -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian MeasureTheory Filter

universe g i o k

/-- Replace only the coefficients of a row of orbital integrals. -/
def OrbitRow.withWeights {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} {Y : Type} [TopologicalSpace Y]
    [MulAction G Y] (A : OrbitRow ν Y) (w : Fin A.count → ℂ) : OrbitRow ν Y where
  count := A.count
  term j := { A.term j with weight := w j }

/-- Transport all the regular slices, the normalized coefficient and the quotient
integral limit using one additive character for the classical trace forms. -/
def WhittakerRayStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} (T : F.TopologicalData),
    letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : SelfDualHaar T ψ),
    ∀ {V V' V₁ V₂ : Type}
      [AddCommGroup V] [Module F.Carrier V] [FiniteDimensional F.Carrier V]
      [TopologicalSpace V] [IsModuleTopology F.Carrier V]
      [AddCommGroup V'] [Module F.Carrier V'] [FiniteDimensional F.Carrier V']
      [TopologicalSpace V'] [IsModuleTopology F.Carrier V']
      [AddCommGroup V₁] [Module F.Carrier V₁] [FiniteDimensional F.Carrier V₁]
      [TopologicalSpace V₁] [IsModuleTopology F.Carrier V₁]
      [AddCommGroup V₂] [Module F.Carrier V₂] [FiniteDimensional F.Carrier V₂]
      [TopologicalSpace V₂] [IsModuleTopology F.Carrier V₂]
      (β : LinearMap.BilinForm F.Carrier V) (β' : LinearMap.BilinForm F.Carrier V')
      (β₁ : LinearMap.BilinForm F.Carrier V₁) (β₂ : LinearMap.BilinForm F.Carrier V₂)
      (C C₁ C₂ : CartanLines F.Carrier), ClassicalTriple β β₁ β₂ C C₁ C₂ →
      ∀ e : V' ≃ₗ[F.Carrier] V₁ × V₂,
      (∀ x y, β' x y = β₁ (e x).1 (e y).1 + β₂ (e x).2 (e y).2) →
      ∀ {W W₁ W₂ : Type}
        [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
        [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
        (σ : Module.End ℂ W) (σ₁ : Module.End ℂ W₁) (σ₂ : Module.End ℂ W₂),
      TorusAction C σ → TorusAction C₁ σ₁ → TorusAction C₂ σ₂ →
      ∀ {Q H : Type} (Δ : Outer.WhittakerFactors Q H),
      (Δ.epsilon : ℂ) = spectralTate T ψ μ C.a σ /
        (spectralTate T ψ μ C₁.a σ₁ * spectralTate T ψ μ C₂.a σ₂) →
      ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [MulAction G V]
        {I : Type i} {O : Type o} (A : OrbitRow ν V) (D : CharacterGerm.{i,0,o,k} I V O)
        (s : F.Carrierˣ) (r₀ : O) (Λ : O → ℂ) (t : Fin A.count → Q)
        (δ : Fin A.count → H) (w : Fin A.count → ℂ),
      let B := A.withWeights (fun j => w j * splittingWeight Δ (t j) (δ j))
      let Λ' := fun r => (Δ.epsilon : ℂ) * Λ r
      (∀ j, (A.term j).weight = w j * Δ.weight (t j) (δ j)) →
      B.RegularSlices D s Λ → Λ r₀ = 1 →
      A.RegularSlices D s Λ' ∧
      (∀ n, A.ray D.dim s n = (Δ.epsilon : ℂ) • B.ray D.dim s n) ∧
      (∃ (j : Fin A.count) (L : WeilData ψ β β'), L.Kottwitz ∧
        L.Δw = Δ.weight (t j) (δ j) ∧ L.Δopp = splittingWeight Δ (t j) (δ j) ∧
        Λ' r₀ = normalizedNilpotentFactor L.Δw L.Δopp 1 ∧
        fourierTransferFactor ψ β β' * Λ' r₀ = 1) ∧
      ∀ [NonarchimedeanGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G]
        [ContinuousSMul G V] [SMulCommClass G F.Carrier V] [Fintype O]
        {b : ℕ} (χ : V → Fin b → F.Carrier),
      letI := t2Space_of_finiteDimensional F.Carrier V
      Tendsto (fun n : ℕ => ((s : F.Carrier) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius s‖ < 1 →
      Continuous χ → (∀ (g : G) y, χ (g • y) = χ y) → D.FiniteCone G (χ ⁻¹' {χ 0}) →
      (∀ r, SquareHomogeneous F.Carrier (D.regular r) D.dim) →
      (∀ j, SquareHomogeneous F.Carrier (D.lower j) (D.lowerDim j)) → ∀ φ,
      Tendsto (fun n => A.ray D.dim s n φ) atTop (𝓝 (∑ r, Λ' r * D.regular r φ))

end Langlands.Endoscopy.Tempered
