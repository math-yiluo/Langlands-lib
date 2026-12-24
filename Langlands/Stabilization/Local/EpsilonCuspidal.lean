import Langlands.Stabilization.Local.EpsilonMap
import Langlands.Stabilization.Local.Weighted.EndoscopicInductionStatement
import Langlands.Stabilization.Local.Weighted.DescentGeometryStatement

/-! # Cuspidality of the nonarchimedean defect map, MW VIII.4.4 -/

noncomputable section
namespace Langlands.Stabilization.Local.Epsilon
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm Weighted

universe u v w z t e b l

/-- Ordinary descent from a proper Levi `R` of `M`, the transfer data for
endoscopic descent and comparison on the proper ambient Levis. -/
structure ProperDescent (M R : LeviChart.{u,v,w}) (B : Tests.{u,w})
    {Y : Type z} [TopologicalSpace Y] (pR : R.Index → Y)
    (I IE : Dist M.orb.compact →ₗ[ℂ] Dist B)
    (A : Type e) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (W : Type b) [Group W] [TopologicalSpace W]
    (ι κ Λ : Type l) [Fintype ι] [Fintype κ] [Fintype Λ] where
  aG : Submodule ℝ A
  aM : Submodule ℝ A
  aR : Submodule ℝ A
  aL : Λ → Submodule ℝ A
  gm : aG ≤ aM
  strict : aM < aR
  gl : ∀ l, aG ≤ aL l
  lr : ∀ l, aL l ≤ aR
  L : Λ → Tests.{u,w}
  c : M.orb.compact.Q →ₗ[ℂ] R.orb.compact.Q
  f : ∀ l, B.Q →ₗ[ℂ] (L l).Q
  ord : ∀ l, Dist R.orb.compact →ₗ[ℂ] Dist (L l)
  ordinary : ∀ τ ∈ supportedOn R.orb.compact pR Set.univ, I (c.dualMap τ) =
    ∑ l, (descentD aG aR aM (aL l) : ℂ) • (f l).dualMap (ord l τ)
  E : ι → WeightedTransfer R.orb.compact W
  D : κ → WeightedTransfer M.orb.compact W
  U : ∀ i, Submodule ℂ (Dist (E i).target)
  V : ∀ j, Submodule ℂ (Dist (D j).target)
  span : supportedOn R.orb.compact pR Set.univ ≤ LinearMap.range (leviTransferSum E U)
  j : ι → κ
  c' : ∀ i, (D (j i)).target.Q →ₗ[ℂ] (E i).target.Q
  top : ∀ k, Dist (D k).target →ₗ[ℂ] Dist B
  lower : ∀ l i, Dist (E i).target →ₗ[ℂ] Dist (L l)
  kerTop : LinearMap.ker (leviTransferSum D V) ≤ LinearMap.ker (weightedFamilySum D V top)
  kerLower : ∀ l, LinearMap.ker (leviTransferSum E U) ≤ LinearMap.ker (weightedFamilySum E U (lower l))
  allowed : ∀ i, ∀ δ ∈ U i, (c' i).dualMap δ ∈ V (j i)
  transfer : ∀ i b, (E i).transfer (c b) = c' i ((D (j i)).transfer b)
  individual : ∀ i, ∀ δ ∈ U i, top (j i) ((c' i).dualMap δ) =
    ∑ l, (descentD aG aR aM (aL l) : ℂ) • (f l).dualMap (lower l i δ)
  computes : ∀ γ ∈ LinearMap.range (leviTransferSum D V), IE γ = endoscopicIntegral D V top γ
  comparison : ∀ l, aL l ≠ aG → ∀ τ ∈ supportedOn R.orb.compact pR Set.univ,
    endoscopicIntegral E U (lower l) τ = ord l τ

/-- At every proper Levi the defect vanishes on induced geometric
distributions and the corresponding almost compact constant term is zero. -/
def EpsilonCuspidalStatement : Prop :=
  EndoscopicInductionLaws.{u,w,b,l,l,l,e} → DescentGeometryLaws.{e,b} → QuotientStatement.{u,w} →
  ∀ (M R : LeviChart.{u,v,w}) (B : Tests.{u,w}) {Y Y' : Type z}
    [TopologicalSpace Y] [TopologicalSpace Y'] (p : M.Index → Y) (pR : R.Index → Y')
    {Z : Type t} [TopologicalSpace Z] (q : B.Index → Z) (X : Set Z) (V : Set M.Index)
    (I IE : Dist M.orb.compact →ₗ[ℂ] Dist B) (P : Parameters M p)
    (θ : B.Q →ₗ[ℂ] M.orb.almost.Q) (ε : tests00 B q X →ₗ[ℂ] M.orb.almost.Q),
    Realizes M B p q X V I IE P θ ε →
  ∀ {A : Type e} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {W : Type b} [Group W] [TopologicalSpace W] {ι κ Λ : Type l} [Fintype ι] [Fintype κ] [Fintype Λ]
    (S : ProperDescent M R B pR I IE A W ι κ Λ),
    (∀ τ ∈ supportedOn R.orb.compact pR Set.univ,
      S.c.dualMap τ ∈ supportedOn M.orb.compact p Set.univ) →
    ∀ ρ, P.IsEvaluation ρ → ∀ C : M.orb.almost.Q →ₗ[ℂ] R.orb.almost.Q,
    (∀ i x, R.orb.almost.eval i (C x) = ρ (S.c.dualMap (R.orb.compact.eval i)) x) →
    (∀ τ ∈ supportedOn R.orb.compact pR Set.univ, IE (S.c.dualMap τ) = I (S.c.dualMap τ) ∧
      ∀ f, ρ (S.c.dualMap τ) (ε f) = 0) ∧ C.comp ε = 0

end Langlands.Stabilization.Local.Epsilon
