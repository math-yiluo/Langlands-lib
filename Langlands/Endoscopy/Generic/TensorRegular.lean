import Langlands.Endoscopy.Generic.TensorComparison

/-! # A regular test with three outer actions -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory ClassicalPacket Filter Whittaker

universe g h i j v w o p q k l d n s t

/-- Unaveraged transfer to a product and separate compatibility with the
three actions, for an arbitrary finite source family. -/
def TensorRegularStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] [μ.IsMulRightInvariant]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    [ν.Regular] [ν.IsMulRightInvariant]
    {K : Type h} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [LocallyCompactSpace K] [TotallyDisconnectedSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (ρ : Measure K) [ρ.IsHaarMeasure]
    [ρ.Regular] [ρ.IsMulRightInvariant]
    {I : Type i} {J J' : Type j} [Fintype I] [Fintype J] [Fintype J']
    (π : CharacterFamily.{g,i,v} G I) (σ : CharacterFamily.{h,j,w} H J)
    (σ' : CharacterFamily.{h,j,w} K J')
    (adm : ∀ i j, IsAdmissible (MixedProductTensor.external (σ.rep i) (σ'.rep j)))
    (irr : ∀ i j, (MixedProductTensor.external (σ.rep i) (σ'.rep j)).IsIrreducible)
    (M : SchwartzBruhat G → SchwartzBruhat (H × K) → Prop)
    (U : Subgroup G) (χ : U →* ℂˣ)
    {O : Type o} {R : Type p} {S : Type q} [Fintype O] [Fintype R] [Fintype S]
    (V : R → Subgroup H) (ξ : ∀ r, V r →* ℂˣ) (N : S → Subgroup K) (η : ∀ s, N s →* ℂˣ)
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (B : GermModel.{h,j,w,p,l} ψ ν σ R)
    (B' : GermModel.{h,j,w,q,d} ψ ρ σ' S) (T : TensorExpansion adm irr B B')
    [ContinuousSMul H B.Y] [ContinuousSMul K B'.Y]
    [SMulCommClass H F B.Y] [SMulCommClass K F B'.Y]
    {b₁ b₂ : ℕ} (f : B.Y → Fin b₁ → F) (f' : B'.Y → Fin b₂ → F)
    (a : G ≃ₜ* G) (b : H ≃ₜ* H) (e : K ≃ₜ* K)
    (r₀ : O) (forms : WeilData ψ A.β T.model.β) (Δ : O → ℂ) (c : ℕ → Fˣ)
    (L : SchwartzBruhat A.Y → SchwartzBruhat T.model.Y → Prop),
    A.Orbital → GermModel.AtOrbit.{g,i,v,o,k,n} A r₀ U χ →
    (∀ x, GermModel.AtOrbit.{h,j,w,p,l,s} B x (V x) (ξ x)) →
    (∀ y, GermModel.AtOrbit.{h,j,w,q,d,t} B' y (N y) (η y)) →
    B.D.InvariantFiber (G := H) f → B'.D.InvariantFiber (G := K) f' →
    A.Symmetry a → B.Symmetry b → B'.Symmetry e →
    forms.Kottwitz → Δ r₀ = normalizedNilpotentFactor forms.Δw forms.Δopp 1 →
    Tendsto (fun i => (c i : F)) atTop (𝓝 0) → A.TransfersTo T.model c M L Δ →
    ∃ (test : RegularTest.{g,h,i,j,v,w,o,max p q,k,max l d p q} μ (ν.prod ρ) π
        (tensorFamily σ σ' adm irr) M U χ (P := R × S) (fun x => (V x.1).prod (N x.2))
        (fun x => prodCharacter (ξ x.1) (η x.2)))
      (source : SchwartzBruhat test.Y →ₗ[ℂ] SchwartzBruhat test.Y)
      (left right : SchwartzBruhat test.Z →ₗ[ℂ] SchwartzBruhat test.Z),
      OuterCompatible test.A a source ∧ OuterCompatible test.B (productAut b (.refl _)) left ∧
        OuterCompatible test.B (productAut (.refl _) e) right

end Langlands.Endoscopy.Generic
