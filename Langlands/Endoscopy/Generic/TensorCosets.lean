import Langlands.Endoscopy.Tempered.CosetTransferStatement
import Langlands.HarmonicAnalysis.Distribution.TensorProduct
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPiStatement

/-! # Testing the transfer equations on pairs of lattice cosets -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory

universe g h k l n

/-- Finite volume and character equations on the two factors suffice even
for nonsplit lattices in the direct sum. -/
def TensorCosetsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {ρ : Measure K}
    {L : Type l} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [MeasurableSpace L] [BorelSpace L] {κ : Measure L}
    {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [MulAction G Y]
    {Z : Type} [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]
    [TopologicalSpace Z] [IsModuleTopology F Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction H Z]
    {P : Type} [AddCommGroup P] [Module F P] [FiniteDimensional F P]
    [TopologicalSpace P] [IsModuleTopology F P] [MeasurableSpace P] [BorelSpace P] [MulAction K P]
    [MulAction L (Z × P)] {R : Type n}
    (X : R → OrbitRow μ Y) (A : R → OrbitRow ν Z) (B : R → OrbitRow ρ P)
    (T : R → OrbitRow κ (Z × P)) (dY : Measure Y) {e : Y → Y → ℂ} (he : IsSelfDualBicharacter e)
    {β : LinearMap.BilinForm F Z} {β' : LinearMap.BilinForm F P}
    (ha : β.IsSymm) (na : β.Nondegenerate) (dA : AdditiveHaarMeasure Z)
    (hb : β'.IsSymm) (nb : β'.Nondegenerate) (dB : AdditiveHaarMeasure P)
    (ht : (prodBilinForm β β').IsSymm) (nt : (prodBilinForm β β').Nondegenerate)
    (dT : AdditiveHaarMeasure (Z × P)) (γ : ℂ),
    letI := t2Space_of_finiteDimensional F Z
    letI := t2Space_of_finiteDimensional F P
    letI := IsModuleTopology.isTopologicalAddGroup F Z
    letI := IsModuleTopology.isTopologicalAddGroup F P
    let a := isSelfDualBicharacter_pairingCharacter ψ ha na
    let b := isSelfDualBicharacter_pairingCharacter ψ hb nb
    dT.measure = dA.measure.prod dB.measure →
    (∀ i, (T i).value = Distribution.tensor (A i).value (B i).value) →
    (∀ x : LatticeCoset Y, ∃ m : ℕ, ∃ u : Fin m → LatticeCoset Z, ∃ v : Fin m → LatticeCoset P,
      ∀ S : Finset R, ∃ c : Fin m → ℂ, ∀ i ∈ S,
        (X i).volume x = ∑ j, c j * ((A i).volume (u j) * (B i).volume (v j))) →
    (∀ (i : R) (U : Finset (LatticeCoset Y)) (V : Finset (LatticeCoset Z × LatticeCoset P)),
      ∃ S : Finset R, ∃ c : R → ℂ,
        (∀ x ∈ U, γ * (X i).gauss dY he x = ∑ j ∈ S, c j * (X j).volume x) ∧
        (∀ x ∈ V, (A i).gauss dA.measure a x.1 * (B i).gauss dB.measure b x.2 =
          ∑ j ∈ S, c j * ((A j).volume x.1 * (B j).volume x.2))) →
    CosetVolumes X T ∧ CosetIntegrals X T dY he dT.measure
      (isSelfDualBicharacter_pairingCharacter ψ ht nt) γ

end Langlands.Endoscopy.Generic
