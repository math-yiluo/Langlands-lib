import Langlands.Endoscopy.Weighted.ParabolicIncidence
import Langlands.Endoscopy.Weighted.UnitExtension
import Langlands.Endoscopy.Weighted.UnitIntegrability

/-! # Equisingular unit slices from point integrals in a parabolic chart -/

noncomputable section
open Filter Topology MeasureTheory Langlands.LocalField
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v t s e l

/-- At each relevant point use a single Levi orbital distribution with its
ambient value. Only the Levi integral is assumed absolutely convergent. -/
def LeviSlices.PointIntegrals {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y]
    {p : A.Index → Y} {R : Ordinary A} {O : OrbitalSpace A p}
    (D : LeviSlices.{u,v,s,e} R O) (F : Type t) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (Δ : Y → F) (y : Y) : Prop :=
  ∀ x, O.π x = y → (∀ g : O.G, g • x = x → O.ω g = 1) →
  ∃ (H : D.OrbitMeasures)
    (hZ : H.Z ≤ R.space.centralizer (D.incl x)) (hω : ∀ z : H.Z, D.ω z = 1)
    (L N : Type l) (_ : AddCommGroup L) (_ : Module F L) (_ : FiniteDimensional F L)
    (_ : AddCommGroup N) (_ : Module F N) (_ : FiniteDimensional F N)
    (α : L ≃ₗ[F] L) (β : N ≃ₗ[F] N) (τ : Dist A),
    (1 - β.toLinearMap).det = Δ y ∧ twistedDiscriminantFactor F α ≠ 0 ∧
    (∀ f, Integrable (D.leviOrbit H x f) H.νM ∧
      τ (O.test f) = (twistedDiscriminantFactor F α : ℂ) * ∫ q, D.leviOrbit H x f q ∂H.νM) ∧
    R.r τ = (twistedDiscriminantFactor F (α.prodCongr β) : ℂ) *
      ∫ q, twistedIntegrand R.space (D.incl x) H.Z hZ D.ω hω
        (R.coset.indicator fun _ => 1) (fun g => twistedWeight D.Φ D.a (D.height g))
        (fun z g => by simpa using D.invariant ⟨z.val, H.sub z.property⟩ g 1 (one_mem _)) q ∂H.νG

/-- The parabolic bounds give proper incidence and absolute convergence on
the ambient quotient. The same data then give the local slice formula. -/
def UnitSliceStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y]
    [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    {p : A.Index → Y} {R : Ordinary A} [T2Space R.G] [LocallyCompactSpace R.G]
    [TopologicalSpace R.X] [T2Space R.X] {O : OrbitalSpace A p}
    (D : LeviSlices.{u,v,s,e} R O) (N : Subgroup R.G) (a : R.G) (c : Y) (Δ : Y → F),
    R.space.IsTopological → Continuous D.groupEquiv.symm → (∀ g, ‖(O.ω g : ℂ)‖ = 1) →
    ContractingRadical R.space D.incl N a → IsolatedRadical R.space D.incl N O.π c →
    (∀ g : R.G, ∃ m ∈ D.M, ∃ n ∈ N, ∃ k ∈ R.measure.K, g = m * n * k) →
    ContinuousAt Δ c → Δ c ≠ 0 →
    (∀ᶠ y in 𝓝 c, D.ratio y = (Real.sqrt (residueNormalizedAbsoluteValue F (Δ y)) : ℂ) ∧
      D.PointIntegrals.{u,v,t,s,e,l} F Δ y) →
    D.UnitData.{u,v,t,e,l,s} F c ∧ D.AtClass c

end Langlands.Endoscopy.Weighted.Unramified
