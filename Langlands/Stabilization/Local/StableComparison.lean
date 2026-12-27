import Langlands.Stabilization.Local.StableLink
import Langlands.Stabilization.Local.StableSupport
import Langlands.Stabilization.Local.StableVanishing
import Langlands.Stabilization.Local.CompactClass
import Langlands.Stabilization.Local.Schwartz.CuspidalVanishing

/-! # Stability of stable compact theta and stable compact weighted integrals, MW VIII.4.2 -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.StableSystem
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm CompactSystem
  HarmonicAnalysis GMFamily Spectral Chamber Schwartz

universe u v w r k x z p q t m n c y g s e h b d

/-- MW VIII.4.2, the proof of Propositions VIII.2.2 and VIII.2.5 at a node `G`.

The stable compact theta `S.stableTheta pst θc` lands in the almost compact stable
quotient `O.almost.Q` of the bottom Levi, given by the orbital chart `O`; `δ i` is the
stable distribution with values `O.almost.eval i`, and `Δ` is a set of stable
distributions containing them. Assume the ordinary link VIII.1.9(3), the stable link
VIII.4.1(ii), the passage of compactness to the stable integrals, the stable chamber
vanishing VIII.2.4, the compact-class criterion and the Fourier expansion of regular
functions. Assume the link data for every distribution of `Δ`, the compactness VIII.1.9(2)
of the ordinary integrals at the points `δ i`, finiteness of the heights met by a compact
set, the ordinary chamber vanishing VIII.1.8 with its denominators, regularity of the
spectral functions of compact classes, and the separation of compact cuspidal classes by
stable elliptic characters at `λ = 0` as used in VIII.4.2, p. 973. The criterion in
XI.5.2(i) uses all stable tempered tests, so the reduction to elliptic tests on
cuspidal classes needs an induction argument. At the node `G`, let the
bottom theta of the link be the stable compact theta, followed by `j`, and the bottom
stable form at `δ i` be the value at `δ i`; let deep shifts exist, and let the inductive
inputs hold for inputs with zero stable image: the higher theta values vanish and the
stable compact theta is cuspidal. Then stable compact theta and every stable compact
weighted integral at a distribution of `Δ` descend to stable classes at `G`. -/
def StableComparisonStatement : Prop :=
  CompactSystem.LinkStatement.{u,v,x,z} → StableLinkStatement.{u,v,w,r,k,x,z,p,q,t} →
  StableSupportStatement.{u,v,w,r,k,g,s,c} →
  VanishingStepStatement.{e,r} → StableVanishingStatement.{u,v,w,r,m,k,e} →
  OrbitalChart.CompactClassStatement.{m,n,c} → RegularChamberStatement.{e} →
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W)
    {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {Ht : Type n} [AddCommGroup Ht] {DH : HeightChart M Ht} {κ : Type c}
    (O : OrbitalChart DH κ)
    {U : Type y} [AddCommGroup U] [Module ℂ U] (pst : U →ₗ[ℂ] O.almost.Q) (θc : Row A U)
    {D : Tests.{u,v}} (cI : ∀ G, Dist D →ₗ[ℂ] Dist (A G)) (Δ : Set (Dist D))
    (δ : κ → Dist D)
    {L : ι → Type x} [∀ G, PartialOrder (L G)] [∀ G, OrderBot (L G)] [∀ G, OrderTop (L G)]
    [∀ G, Fintype (L G)] {Y : ∀ G, L G → Type t}
    [∀ G l, AddCommGroup (Y G l)] [∀ G l, Module ℂ (Y G l)]
    (P : Dist D → ∀ G l, Module.Dual ℂ (Y G l)) (θ : ∀ G l, (A G).Q →ₗ[ℂ] Y G l)
    (K : Type g) {X : Type s} [Group K] [MulAction K X] [TopologicalSpace X]
    (supp : κ → Set X)
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : Submodule ℝ E} {Λ : AddSubgroup a}
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    {Rep : Type h} (tr : Rep → O.almost.Q →ₗ[ℂ] (Torus Λ → ℂ))
    (Dc : Rep → S.ChamberData a Λ)
    {Lev : Type b} {C : Lev → Type d} [∀ R, AddCommGroup (C R)] [∀ R, Module ℂ (C R)]
    (cst : ∀ R, O.almost.Q →ₗ[ℂ] C R),
    (∀ δ' ∈ Δ, LinkData.{u,v,w,r,k,x,z,p,q,t} S cI δ' (P δ') θ) → (∀ i, δ i ∈ Δ) →
    (∀ G, SupportedOnCompact K supp fun i (x : (A G).Q) => cI G (δ i) x) →
    (∀ Ω : Set X, IsCompact Ω →
      ∃ T : Finset Ht, ∀ i, O.ht i ∉ T → Disjoint (supp i) (saturation K Ω)) →
    FullLattice Λ →
    (∀ ρ, (Dc ρ).Vanishes σ (tr ρ) fun G => pst.comp (θc G)) →
    (∀ ρ y, tr ρ (O.ofCompact y) ∈ regular Λ) →
    (∀ y, (∀ R, cst R (O.ofCompact y) = 0) →
      (∀ ρ, tr ρ (O.ofCompact y) (point Λ 0) = 0) → O.ofCompact y = 0) →
    ∀ (G : ι) (j : O.almost.Q →ₗ[ℂ] Y G ⊥),
    θ G ⊥ = j.comp (S.stableTheta pst θc G) →
    (∀ i y, P (δ i) G ⊥ (j y) = O.almost.eval i y) →
    (∀ ρ (x : (A G).Q), ∃ w ν : parabolics ((Dc ρ).roots G) a → (a →ₗ[ℝ] ℝ),
      IsDeep w ν ((Dc ρ).poles G x)) →
    (∀ f, S.proj G f = 0 → ∀ l, l ≠ ⊥ → θ G l f = 0) →
    (∀ f, S.proj G f = 0 → ∀ R, cst R (S.stableTheta pst θc G f) = 0) →
    S.Descends (fun G' => pst.comp (θc G')) G ∧
      ∀ δ' ∈ Δ, S.Descends (fun G' => cI G' δ') G

end Langlands.Stabilization.Local.StableSystem
