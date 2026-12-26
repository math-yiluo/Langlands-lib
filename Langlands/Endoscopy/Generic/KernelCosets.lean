import Langlands.Endoscopy.Generic.RowFourier
import Langlands.Endoscopy.Generic.TensorCosets

/-! # Lattice transfer from regular kernels for simple and product targets -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Tempered

universe o g h b i y z

/-- Analytic inputs on regular parameters, with Howe finiteness and local
patches required only on the target. -/
def KernelMatching {Y : Type y} [TopologicalSpace Y]
    {Z : Type z} [AddCommGroup Z] [TopologicalSpace Z] {I : Type i}
    (A : I → Distribution Y) (B : I → Distribution Z)
    (T : Module.End ℂ (SchwartzBruhat Y)) (U : Module.End ℂ (SchwartzBruhat Z))
    (γ : ℂ) : Prop :=
  γ ≠ 0 ∧ RowBounds A B ∧
  ∃ (Ω : Type o) (_ : TopologicalSpace Ω) (_ : MeasurableSpace Ω)
    (m : Measure Ω) (p : Ω → I) (k : I → Ω → ℂ),
    RowKernel A B T U γ m p k ∧ RowPatches A B m p

/-- Both the single target coset criteria and the rectangular criteria for
two independently measured targets. -/
def KernelCosetsStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [CompactOpenExhaustion Y] [MulAction G Y]
    {I : Type i} (X : I → OrbitRow μ Y) (dY : Measure Y) [dY.IsAddHaarMeasure]
    {e : Y → Y → ℂ} (he : IsSelfDualBicharacter e) (γ : ℂ),
    let T := bicharacterFourierSB dY he
    let A := fun i => (X i).value
    (∀ {Z : Type z} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
      [MeasurableSpace Z] [BorelSpace Z] [CompactOpenExhaustion Z] [MulAction H Z]
      (R : I → OrbitRow ν Z) (dZ : Measure Z) [dZ.IsAddHaarMeasure] {e' : Z → Z → ℂ}
      (he' : IsSelfDualBicharacter e'),
      KernelMatching.{o} A (fun i => (R i).value) T (bicharacterFourierSB dZ he') γ →
      CosetVolumes X R ∧ CosetIntegrals X R dY he dZ he' γ) ∧
    ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (ψ : UnitaryAdditiveCharacter F)
      {K : Type b} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [MeasurableSpace K] [BorelSpace K] {ρ : Measure K}
      {Z : Type} [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]
      [TopologicalSpace Z] [IsModuleTopology F Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction H Z]
      {P : Type} [AddCommGroup P] [Module F P] [FiniteDimensional F P]
      [TopologicalSpace P] [IsModuleTopology F P] [MeasurableSpace P] [BorelSpace P] [MulAction K P]
      (R : I → OrbitRow ν Z) (S : I → OrbitRow ρ P)
      {β : LinearMap.BilinForm F Z} {β' : LinearMap.BilinForm F P}
      (ha : β.IsSymm) (na : β.Nondegenerate) (dR : AdditiveHaarMeasure Z)
      (hb : β'.IsSymm) (nb : β'.Nondegenerate) (dS : AdditiveHaarMeasure P)
      (ht : (prodBilinForm β β').IsSymm) (nt : (prodBilinForm β β').Nondegenerate)
      (dU : AdditiveHaarMeasure (Z × P)),
      letI := t2Space_of_finiteDimensional F Z
      letI := t2Space_of_finiteDimensional F P
      letI := IsModuleTopology.isTopologicalAddGroup F Z
      letI := IsModuleTopology.isTopologicalAddGroup F P
      letI := secondCountableTopology_of_finiteDimensional F Z
      letI := secondCountableTopology_of_finiteDimensional F P
      let a := isSelfDualBicharacter_pairingCharacter ψ ha na
      let b' := isSelfDualBicharacter_pairingCharacter ψ hb nb
      let U := bicharacterFourierSB dU.measure (isSelfDualBicharacter_pairingCharacter ψ ht nt)
      dU.measure = dR.measure.prod dS.measure →
      KernelMatching.{o} A (fun i => Distribution.tensor (R i).value (S i).value) T U γ →
      (∀ x : LatticeCoset Y, ∃ m : ℕ, ∃ u : Fin m → LatticeCoset Z, ∃ v : Fin m → LatticeCoset P,
        ∀ D : Finset I, ∃ c : Fin m → ℂ, ∀ i ∈ D,
          (X i).volume x = ∑ j, c j * ((R i).volume (u j) * (S i).volume (v j))) ∧
      (∀ (i : I) (V : Finset (LatticeCoset Y)) (W : Finset (LatticeCoset Z × LatticeCoset P)),
        ∃ D : Finset I, ∃ c : I → ℂ,
          (∀ x ∈ V, γ * (X i).gauss dY he x = ∑ j ∈ D, c j * (X j).volume x) ∧
          (∀ x ∈ W, (R i).gauss dR.measure a x.1 * (S i).gauss dS.measure b' x.2 =
            ∑ j ∈ D, c j * ((R j).volume x.1 * (S j).volume x.2)))

end Langlands.Endoscopy.Generic
