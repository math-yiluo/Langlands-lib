import Langlands.Endoscopy.Generic.TensorTransfer
import Langlands.Endoscopy.Generic.TensorCharts
import Langlands.Endoscopy.Generic.TensorCosets
import Langlands.Endoscopy.LieTrace.ComparisonReduction

/-! # Product transfer with the change of splitting at the distinguished orbit -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe g h i j v w o p q k l d n

set_option maxHeartbeats 1700000 in
/-- Retain the full distinguished Kostant coefficient when using the two
factorwise lattice tests, including a possible nontrivial splitting sign. -/
def KostantTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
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
    (A : GermModel.{g,i,v,o,k} ψ dg π O) (B : GermModel.{h,j,w,p,l} ψ ν σ R)
    (B' : GermModel.{h,j,w,q,d} ψ ρ σ' S) (T : TensorExpansion adm irr B B')
    [ContinuousSMul G A.Y] [SMulCommClass G F A.Y]
    [ContinuousSMul H B.Y] [ContinuousSMul K B'.Y]
    [SMulCommClass H F B.Y] [SMulCommClass K F B'.Y]
    {Q : Type n} (X : Q → OrbitRow dg A.Y) (Z : Q → OrbitRow ν B.Y) (Z' : Q → OrbitRow ρ B'.Y)
    (M : SchwartzBruhat G → SchwartzBruhat (H × K) → Prop)
    {b b₁ b₂ : ℕ} (u : A.Y → Fin b → F) (f : B.Y → Fin b₁ → F) (f' : B'.Y → Fin b₂ → F)
    (r₀ : O) (E : WeilData ψ A.β T.model.β) (Δ : O → ℂ) (r r' : ℕ) (q₀ : Q) (s : Fˣ)
    {K₀ : Type} [Field K₀] [Algebra F K₀] {G₀ H₀ : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G₀.X.hom] [IsAffineHom H₀.X.hom]
    [LocallyOfFiniteType G₀.X.hom] [LocallyOfFiniteType H₀.X.hom] {D : OrdinaryData G₀ H₀}
    (row : OrdinaryRow K₀ D) (i₀ : Fin row.X.n) (P : Kernel G₀ ψ) (P' : Kernel H₀ ψ)
    (a : A.Y ≃ₜ+ Space G₀) (a' : T.model.Y ≃ₜ+ Space H₀),
    (∀ x, A.β x x = P.pairing.form (a x) (a x)) →
    (∀ x, T.model.β x x = P'.pairing.form (a' x) (a' x)) → E.Kottwitz →
    D.Δ row.y (row.X.point i₀) = normalizedNilpotentFactor E.Δw E.Δopp 1 →
    Δ r₀ = D.Δ row.y (row.X.point i₀) →
    letI := t2Space_of_finiteDimensional F B.Y
    letI := t2Space_of_finiteDimensional F B'.Y
    letI := IsModuleTopology.isTopologicalAddGroup F A.Y
    letI := IsModuleTopology.isTopologicalAddGroup F B.Y
    letI := IsModuleTopology.isTopologicalAddGroup F B'.Y
    letI : MulAction (H × K) (B.Y × B'.Y) := T.model.act
    let h₀ := isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg
    let h₁ := isSelfDualBicharacter_pairingCharacter ψ B.symm B.nondeg
    let h₂ := isSelfDualBicharacter_pairingCharacter ψ B'.symm B'.nondeg
    (∀ x : LatticeCoset A.Y, ∃ m : ℕ, ∃ v : Fin m → LatticeCoset B.Y,
      ∃ v' : Fin m → LatticeCoset B'.Y, ∀ U : Finset Q, ∃ c : Fin m → ℂ, ∀ i ∈ U,
        (X i).volume x = ∑ j, c j * ((Z i).volume (v j) * (Z' i).volume (v' j))) →
    (∀ (i : Q) (U : Finset (LatticeCoset A.Y)) (V : Finset (LatticeCoset B.Y × LatticeCoset B'.Y)),
      ∃ S : Finset Q, ∃ c : Q → ℂ,
        (∀ x ∈ U, (P.gamma / P'.gamma) * (X i).gauss A.dY.measure h₀ x =
          ∑ j ∈ S, c j * (X j).volume x) ∧
        (∀ x ∈ V, (Z i).gauss B.dY.measure h₁ x.1 * (Z' i).gauss B'.dY.measure h₂ x.2 =
          ∑ j ∈ S, c j * ((Z j).volume x.1 * (Z' j).volume x.2))) →
    Module.finrank F A.Y = A.D.dim + (r + r') →
    Module.finrank F B.Y = B.D.dim + r → Module.finrank F B'.Y = B'.D.dim + r' →
    FactorNeighborhoods (F := F) X Z Z' A.e B.e B'.e A.D.dim B.D.dim B'.D.dim M →
    A.D.InvariantFiber (G := G) u → B.D.InvariantFiber (G := H) f →
    B'.D.InvariantFiber (G := K) f' →
    Tendsto (fun m : ℕ => ((s : F) ^ 2) ^ m) atTop (𝓝 0) → ‖dilationRadius s‖ < 1 →
    (∀ᶠ m in atTop, ∃ i z w, (X q₀).ray A.D.dim s m = (z * w : ℂ) • (X i).value ∧
      (Z q₀).ray B.D.dim s m = z • (Z i).value ∧ (Z' q₀).ray B'.D.dim s m = w • (Z' i).value) →
    (X q₀).RegularSlices A.D s Δ → (Z q₀).RegularSlices B.D s (fun _ => 1) →
    (Z' q₀).RegularSlices B'.D s (fun _ => 1) →
    let ε := (E.εT ψ : ℂ) / (E.εT' ψ : ℂ)
    Δ r₀ = ε * ((E.extra : ℤ) : ℂ) ∧ (P.gamma / P'.gamma = ε⁻¹ ↔ E.extra = 1) ∧
    fourierTransferFactor ψ A.β T.model.β * Δ r₀ = 1 ∧
    ∃ W : Q → OrbitRow (ν.prod ρ) T.model.Y, (∀ i, TensorRow (Z i) (Z' i) (W i)) ∧
      (∀ i, (W i).value = Distribution.tensor (Z i).value (Z' i).value) ∧
      ∀ t, A.TransfersTo T.model t M (LieMatches X W) Δ

end Langlands.Endoscopy.Generic
