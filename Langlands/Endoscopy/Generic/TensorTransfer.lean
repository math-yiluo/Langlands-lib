import Langlands.Endoscopy.Generic.TensorComparison
import Langlands.Endoscopy.Generic.TensorSlices

/-! # Transfer to an external tensor product from three systems of orbital rows -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter

universe g h i j v w o p q k l d n

/-- Form the product rows and derive the scaled transfer law with its
normalization using individual invariant fibers, rays and slices. -/
def TensorTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    [ν.IsMulRightInvariant]
    {K : Type h} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [LocallyCompactSpace K] [TotallyDisconnectedSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (ρ : Measure K) [ρ.IsHaarMeasure]
    [ρ.IsMulRightInvariant]
    [NonarchimedeanGroup (H × K)]
    {I : Type i} {J J' : Type j}
    (π : CharacterFamily.{g,i,v} G I) (σ : CharacterFamily.{h,j,w} H J)
    (σ' : CharacterFamily.{h,j,w} K J')
    (adm : ∀ i j, IsAdmissible (MixedProductTensor.external (σ.rep i) (σ'.rep j)))
    (irr : ∀ i j, (MixedProductTensor.external (σ.rep i) (σ'.rep j)).IsIrreducible)
    {O : Type o} {R : Type p} {S : Type q} [Fintype O] [Fintype R] [Fintype S]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (B : GermModel.{h,j,w,p,l} ψ ν σ R)
    (B' : GermModel.{h,j,w,q,d} ψ ρ σ' S) (T : TensorExpansion adm irr B B')
    [ContinuousSMul G A.Y] [SMulCommClass G F A.Y]
    [ContinuousSMul H B.Y] [ContinuousSMul K B'.Y]
    [SMulCommClass H F B.Y] [SMulCommClass K F B'.Y]
    {Q : Type n} (Z : Q → OrbitRow ν B.Y) (Z' : Q → OrbitRow ρ B'.Y),
    letI := t2Space_of_finiteDimensional F B.Y
    letI := t2Space_of_finiteDimensional F B'.Y
    letI : MulAction (H × K) (B.Y × B'.Y) := T.model.act
    (∃ W : Q → OrbitRow (ν.prod ρ) T.model.Y, ∀ i, TensorRow (Z i) (Z' i) (W i)) ∧
    ∀ W : Q → OrbitRow (ν.prod ρ) T.model.Y, (∀ i, TensorRow (Z i) (Z' i) (W i)) →
      (∀ i, (W i).value = Distribution.tensor (Z i).value (Z' i).value) ∧
      ∀ (X : Q → OrbitRow μ A.Y) (M : SchwartzBruhat G → SchwartzBruhat (H × K) → Prop)
        {b b₁ b₂ : ℕ} (u : A.Y → Fin b → F) (f : B.Y → Fin b₁ → F) (f' : B'.Y → Fin b₂ → F)
        (r₀ : O) (E : WeilData ψ A.β T.model.β) (Δ : O → ℂ) (r r' : ℕ) (q₀ : Q) (s : Fˣ),
      letI := IsModuleTopology.isTopologicalAddGroup F A.Y
      letI := IsModuleTopology.isTopologicalAddGroup F T.model.Y
      E.Kottwitz → Δ r₀ = normalizedNilpotentFactor E.Δw E.Δopp 1 →
      CosetVolumes X W →
      CosetIntegrals X W A.dY.measure (isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg)
        T.model.dY.measure (isSelfDualBicharacter_pairingCharacter ψ T.model.symm T.model.nondeg)
        (Δ r₀)⁻¹ →
      Module.finrank F A.Y = A.D.dim + (r + r') →
      Module.finrank F B.Y = B.D.dim + r → Module.finrank F B'.Y = B'.D.dim + r' →
      OrbitalNeighborhoods X W F A.e T.model.e A.D.dim T.model.D.dim M →
      A.D.InvariantFiber (G := G) u → B.D.InvariantFiber (G := H) f →
      B'.D.InvariantFiber (G := K) f' →
      Tendsto (fun m : ℕ => ((s : F) ^ 2) ^ m) atTop (𝓝 0) → ‖dilationRadius s‖ < 1 →
      (∀ᶠ m in atTop, ∃ i z w, (X q₀).ray A.D.dim s m = (z * w : ℂ) • (X i).value ∧
        (Z q₀).ray B.D.dim s m = z • (Z i).value ∧ (Z' q₀).ray B'.D.dim s m = w • (Z' i).value) →
      (X q₀).RegularSlices A.D s Δ → (Z q₀).RegularSlices B.D s (fun _ => 1) →
      (Z' q₀).RegularSlices B'.D s (fun _ => 1) →
      fourierTransferFactor ψ A.β T.model.β * Δ r₀ = 1 ∧
      ∀ t, A.TransfersTo T.model t M (LieMatches X W) Δ

end Langlands.Endoscopy.Generic
