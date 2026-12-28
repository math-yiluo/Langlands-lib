import Langlands.Stabilization.Local.Archimedean.RealStableIntegral

/-! # The geometric comparison on the unstable kernel (MW IX.7.3) -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.Archimedean

open CompactSystem

universe w r k t

/-- The span, as functions of the orbital distribution, of the ordinary weighted
integrals in the Levi intervals of the endoscopic family. -/
def realWeightedSpan {M : RealLevi} {D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)}
    {Idx : Type w} (N : Idx → RealIntegralNode M D) : Submodule ℂ (D → ℂ) :=
  Submodule.span ℂ {F | ∃ (H : Idx) (l : (N H).L) (f : ((N H).X l).tests.Test),
    F = fun δ => ((N H).Y l).J ((N H).pair l) M.D.dg D ((N H).span l) δ f}

/-- IX.7.3 (1) gives compactness of the compact stable row on unstable tests
and reduces descent of the stable compact integral to descent of that row.
The passage beyond the regular distributions uses a separate density premise. -/
def StableOrbitalComparisonStatement : Prop :=
  RealCompactIntegralStatement.{0} → RealStableIntegralStatement.{w,r,k} →
  ∀ {M : RealLevi} {D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)}
    {Idx : Type w} (N : Idx → RealIntegralNode M D)
    {B : Idx → Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{0,0,w,r,k} (fun G => (N G).tests) B W),
    (∀ H, (N H).Bounded) →
    (∀ H δ, (N H).tests.kernel ≤ LinearMap.ker ((N H).onTest δ)) →
    (∀ H f, (fun δ => realStableIntegral N S δ H f) ∈ realWeightedSpan N) ∧
    ∀ (G : Idx) {Z : Type t} [AddCommGroup Z] [Module ℂ Z] (pst : M.Iac →ₗ[ℂ] Z)
      (θ : Row (fun H => (N H).tests) M.Iac) (compact : Submodule ℂ Z)
      (Δ : Set D) (eval : D → Z →ₗ[ℂ] ℂ),
      (∀ f ∈ LinearMap.ker (S.proj G), ∀ δ ∈ Δ,
        realStableIntegral N S δ G f = eval δ (S.stableTheta pst θ G f)) →
      (∀ q : Z, ∀ F : D → ℂ, HasRealOrbitalBound M.α F →
        (∀ δ ∈ Δ, F δ = eval δ q) → q ∈ compact) →
      (∀ f ∈ LinearMap.ker (S.proj G), S.stableTheta pst θ G f ∈ compact) ∧
      (S.Descends (fun H => pst.comp (θ H)) G →
        (∀ δ ∈ Δ, S.Descends (realIntegralRow N δ) G) ∧
        ∀ Λ : Set D, (∀ F ∈ realWeightedSpan N, (∀ δ ∈ Δ, F δ = 0) → ∀ δ ∈ Λ, F δ = 0) →
          ∀ δ ∈ Λ, S.Descends (realIntegralRow N δ) G)

end Langlands.Stabilization.Local.Archimedean
