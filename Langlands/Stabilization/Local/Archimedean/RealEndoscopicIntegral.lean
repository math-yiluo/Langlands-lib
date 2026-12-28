import Langlands.Stabilization.Local.Archimedean.RealFirstIntegral
import Langlands.Stabilization.Local.EndoscopicQuotient

/-! # Compact real weighted integrals on a K-space (MW IX.6.10) -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Archimedean
open Weighted

universe w r k l x y z t u

/-- The ordinary data over one component of a K-space Levi. `dist` takes
component coordinates on the allowed distributions and `test` restricts
an ambient test class to the corresponding component. -/
structure RealComponent (A C : Tests.{0,0}) where
  M : RealLevi
  D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)
  N : RealIntegralNode M D
  descends : ∀ δ, N.tests.kernel ≤ LinearMap.ker (N.onTest δ)
  dist : Dist A →ₗ[ℂ] D
  test : C.Q →ₗ[ℂ] N.tests.Q

/-- The endoscopic data over one relevant elliptic Levi datum. The stable
regular distributions have coordinates `dist` in the common orbital span. -/
structure RealIntegralDatum (B C : Tests.{0,0}) (W : Type k) [Group W] [TopologicalSpace W] where
  M : RealLevi
  D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)
  ι : Type w
  N : ι → RealIntegralNode M D
  bounded : ∀ H, (N H).Bounded
  descends : ∀ H δ, (N H).tests.kernel ≤ LinearMap.ker ((N H).onTest δ)
  targets : ι → Tests.{0,0}
  S : StableSystem.{0,0,w,r,k} (fun H => (N H).tests) targets W
  F : EndoscopicFamily.{0,0,w,k,l} C targets W
  dist : Dist B →ₗ[ℂ] D

variable {A B C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]

/-- Ordinary component sum. -/
def realComponentSum {K : Type u} [Fintype K] (L : K → RealComponent A C)
    (γ : Dist A) : Dist C :=
  ∑ p, ((L p).N.onTest ((L p).dist γ)).comp
    ((CompactSystem.representative (L p).N.tests).comp (L p).test)

/-- Individual form on the first endoscopic transfer. -/
def RealIntegralDatum.row (P : RealIntegralDatum.{w,r,k,l} B C W) (δ : Dist B) : Dist C :=
  realFirstIntegral P.N P.S P.F (P.dist δ)

/-- Descent through the presentation of the regular distributions by
transfers, and reduction of comparison to individual data. -/
def RealEndoscopicIntegralStatement : Prop :=
  RealCompactIntegralStatement.{0} → RealStableIntegralStatement.{w,r,k} →
  StableOrbitalComparisonStatement.{w,r,k,0} →
  EndoscopicFamily.EndoscopicThetaStatement.{0,0,w,r,0,k,l,0} →
  RealFirstIntegralStatement.{w,r,k,l} →
  PresentationStatement.{0,0,k,x,y,z,t} → SingleTransferStatement.{0,0,k,x} →
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    {J : Type x} [Fintype J] (E : J → WeightedTransfer A W)
    (U : ∀ i, Submodule ℂ (Dist (E i).target))
    (P : ∀ i, RealIntegralDatum.{w,r,k,l} (E i).target C W)
    (N : ∀ i, Submodule ℂ (U i)) {κ : Type z} (R : κ → RelevantInductions.{0,0,k,x,y} E U),
    LinearMap.ker (leviTransferSum E U) ≤ Submodule.span ℂ (weightedRelations E U N R) →
    (∀ i, ∀ δ ∈ N i, (P i).row δ = 0) →
    ∀ (L : κ → Type t) [∀ r, Fintype (L r)] (d : ∀ r, L r → ℂ)
      (Q : ∀ r, L r → (R r).space →ₗ[ℂ] Dist C),
      (∀ r j δ, (P ((R r).target j)).row ((R r).induce j δ) = ∑ l, d r l • Q r l δ) →
      (∀ r, ∀ a ∈ (R r).automorphisms, ∃ e : L r ≃ L r, ∀ l δ,
        d r l • Q r l (a δ) = d r (e l) • Q r (e l) δ) →
      let T := leviTransferSum E U
      ∃ G : Dist A →ₗ[ℂ] Dist C,
        (∀ q : ∀ i, U i, G (T q) = ∑ i, (P i).row (q i)) ∧
        (∀ G' : Dist A →ₗ[ℂ] Dist C, (∀ q : ∀ i, U i, G' (T q) = ∑ i, (P i).row (q i)) →
          ∀ γ ∈ LinearMap.range T, G' γ = G γ) ∧
        ∀ {K : Type u} [Fintype K] (O : K → RealComponent A C),
          IsLinearMap ℂ (realComponentSum O) ∧
          ((∀ γ ∈ LinearMap.range T, G γ = realComponentSum O γ) ↔
            ∀ i, ∀ δ ∈ U i, (P i).row δ = realComponentSum O ((E i).transfer.dualMap δ))

end Langlands.Stabilization.Local.Archimedean
