import Langlands.Endoscopy.Tempered.OrbitalTransferStatement

/-! # Two successive Lie algebra transfers in principal descent -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Tempered
open scoped _root_.Topology

universe g h k i j o p l m r s z

/-- Recover the intermediate stable regular form from two systems of row
equations. Only the endpoint spaces require character germs. -/
def PrincipalLieStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G}
    {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {η : Measure K}
    {H : Type h} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
    [LocallyCompactSpace H] [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    {ν : Measure H}
    {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X] [TopologicalSpace X]
    [IsModuleTopology F X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] [SMulCommClass G F X]
    {Z : Type z} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [CompactOpenExhaustion Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction K Z]
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [TopologicalSpace Y]
    [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction H Y] [ContinuousSMul H Y] [SMulCommClass H F Y],
    letI := IsModuleTopology.isTopologicalAddGroup F X
    letI := IsModuleTopology.isTopologicalAddGroup F Y
    ∀ (dX : Measure X) [dX.IsAddHaarMeasure] {eX : X → X → ℂ} (hX : IsSelfDualBicharacter eX)
      (dZ : Measure Z) [dZ.IsAddHaarMeasure] {eZ : Z → Z → ℂ} (hZ : IsSelfDualBicharacter eZ)
      (dY : Measure Y) [dY.IsAddHaarMeasure] {eY : Y → Y → ℂ} (hY : IsSelfDualBicharacter eY)
      {I : Type i} {J : Type j} {O : Type o} [Fintype O] {P : Type p} [Fintype P]
      (D : CharacterGerm.{i,0,o,l} I X O) (D' : CharacterGerm.{j,0,p,m} J Y P)
      (γ : ℂ) (Δ : O → ℂ) {R : Type r} {S : Type s}
      (A : R → OrbitRow μ X) (B : R → OrbitRow η Z)
      (B' : S → OrbitRow η Z) (C : S → OrbitRow ν Y)
      {b b' : ℕ} (χ : X → Fin b → F) (χ' : Y → Fin b' → F)
      (r₀ : R) (s₀ : S) (t : Fˣ),
      CosetVolumes A B → CosetIntegrals A B dX hX dZ hZ γ →
      CosetVolumes B' C → CosetIntegrals B' C dZ hZ dY hY 1 →
      D.InvariantFiber (G := G) χ → D'.InvariantFiber (G := H) χ' →
      Tendsto (fun n : ℕ => ((t : F) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius t‖ < 1 →
      (A r₀).RegularSlices D t Δ → (C s₀).RegularSlices D' t (fun _ => 1) →
      (∀ᶠ n in atTop, ∃ (r : R) (s : S) (a c : ℂ),
        (A r₀).ray D.dim t n = a • (A r).value ∧ a • (B r).value = c • (B' s).value ∧
        (C s₀).ray D'.dim t n = c • (C s).value) →
      let std := LieMatches A B
      let nst := LieMatches B' C
      let T := bicharacterFourierSB dX hX
      let T' := bicharacterFourierSB dZ hZ
      let T'' := bicharacterFourierSB dY hY
      (∀ x, ∃ z, std x z) ∧ (∀ z, ∃ y, nst z y) ∧
      (∀ x z, std x z → std (γ • T x) (T' z)) ∧
      (∀ z y, nst z y → nst (T' z) (T'' y)) ∧
      ∃! Λ : Distribution Z,
        (∀ z y, nst z y → Λ z = ∑ j, D'.regular j y) ∧
        (∀ x z, std x z → Λ z = ∑ r, Δ r * D.regular r x) ∧
        (∀ z y, nst z y → ∑ j, D'.regular j (T'' y) = Λ (T' z))

end Langlands.Endoscopy.Generic
