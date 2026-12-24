import Langlands.Stabilization.Ordinary.Spectral.EllipticHeights
import Langlands.Stabilization.Ordinary.Spectral.OrbitalHeightDensity

/-! # The nonarchimedean correction in the height integral -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

open MeasureTheory Langlands.Stabilization.Local Langlands.Stabilization.Local.Schwartz
open Langlands.Stabilization.Local.Spectral Langlands.Stabilization.Local.Epsilon
open Langlands.Stabilization.Local.EpsilonSchwartz Langlands.Stabilization.Geometric
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.HarmonicAnalysis Langlands.HarishChandraSchwartz

namespace Langlands.Stabilization.Ordinary.Spectral

universe z m n t r

variable {V : Type z} [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : AddSubgroup V}
  {G : Type m} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {D : HeightChart G Λ} {J : Type n} (O : OrbitalChart D J)
  (B : Tests.{m,n}) {Y : Type*} [TopologicalSpace Y] {p : J → Y}
  {Z : Type*} [TopologicalSpace Z] (q : B.Index → Z) (X : Set Z) (S : Set J)
  (I IE : Dist O.compact →ₗ[ℂ] Dist B)
  (R : Parameters (leviChart O) p)
  {θ θE : B.Q →ₗ[ℂ] O.almost.Q} {ε : tests00 B q X →ₗ[ℂ] O.almost.Q}
  (hε : Realizes (leviChart O) B p q X S I IE R (θ - θE) ε)
  (χ : Set (O.compact.Q →ₗ[ℂ] ℂ))

include hε in
theorem schwartz_epsilon (f : tests00 B q X)
    (hθ : IsSchwartzClass O χ (θ f.val)) (hE : IsSchwartzClass O χ (θE f.val)) :
    IsSchwartzClass O χ (ε f) := by
  obtain ⟨c, hc⟩ := hε.2.2.2.1
  rw [hc, LinearMap.sub_apply, ← mem_heightClasses_iff]
  exact (heightClasses O (AddEquiv.refl Λ) χ).add_mem
    ((heightClasses O (AddEquiv.refl Λ) χ).sub_mem hθ hE)
    (compact_mem_heightClasses O (AddEquiv.refl Λ) χ _)

include hε in
theorem schwartz_representatives
    (hθ : ∀ f : tests00 B q X, IsSchwartzClass O χ (θ f.val))
    (hE : ∀ f : tests00 B q X, IsSchwartzClass O χ (θE f.val)) :
    ∃ F : tests00 B q X →ₗ[ℂ] D.ac, ∀ f, O.almost.classOf (F f) = ε f ∧
      (∃ K : CompactOpenSubgroup G, IsBiInvariant K.toSubgroup (F f).val) ∧
      (∀ i ∈ S, O.almost.orbital i (F f) =
        IE (O.compact.eval i) f.val - I (O.compact.eval i) f.val) ∧
      IsSchwartz D (pullback O χ) (F f) := by
  obtain ⟨F, hF⟩ := hε.2.2.2.2
  refine ⟨F, fun f => ⟨(hF f).1, (hF f).2, ?_, ?_⟩⟩
  · intro i hi
    change O.almost.eval i (O.almost.classOf (F f)) = _
    rw [(hF f).1]
    exact hε.1 f i hi
  · rintro _ ⟨T, ht, rfl⟩
    have hs := schwartz_epsilon O B q X S I IE R hε χ f (hθ f) (hE f) T ht
    rw [← (hF f).1] at hs
    exact hs

include hε in
theorem schwartz_epsilon_of_assembly (f : tests00 B q X)
    {ι : Type*} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{m,n}}
    (C : CompactSystem A) (φ : ∀ i, (A i).Test →ₗ[ℂ] O.almost.Q)
    (i : ι) (x : (A i).Q) (hθ : θ f.val = C.compactTheta φ i x)
    (hΛ : FullLattice Λ) (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    {κ : Type z} (coroot : κ → V)
    (hφ : ∀ j g, ∀ T ∈ χ, IsWeightedFourier σ coroot (classCoefficient O T (φ j g)))
    {Δ : Diagram.{m,n,t}} [Fintype Δ.E] (P : TransferChart.{m,z,n,t,r} (leviChart O) Δ)
    (Φ : B.Q →ₗ[ℂ] (Λ → Δ.Extended)) (hP : P.Realizes Φ θE)
    (Γ : Δ.E → AddSubgroup V) (N : Δ.E → LeviChart.{m,z,n})
    (e : ∀ d, Γ d ≃+ (N d).A)
    (u : ∀ d, (N d).orb.compact.Q →ₗ[ℂ] (Δ.stable (Δ.top d)).Q)
    (ψ : ∀ d, Set ((N d).orb.compact.Q →ₗ[ℂ] ℂ)) (a : ∀ d, (N d).orb.almost.Q)
    (ha : ∀ d, a d ∈ heightClasses (N d).orb (e d) (ψ d))
    (he : ∀ d (y : Λ) (w : Γ d), (y : V) = w →
      Φ f.val y (Δ.top d) = u d ((N d).orb.component (e d w) (a d)))
    (h0 : ∀ d (y : Λ), (y : V) ∉ Γ d → Φ f.val y (Δ.top d) = 0)
    (hχ : ∀ T ∈ χ, ∃ L, ellipticPullback P L = T ∧ ∀ d, (L d).comp (u d) ∈ ψ d) :
    IsSchwartzClass O χ (ε f) := by
  refine schwartz_epsilon O B q X S I IE R hε χ f ?_
    (schwartz_of_auxiliary P hP χ f.val Γ N e u ψ a ha he h0 hχ)
  rw [hθ]
  exact compactTheta_height O (AddEquiv.refl Λ) χ C φ LinearMap.id hΛ σ coroot hφ i x

variable [FiniteDimensional ℝ V] [DiscreteTopology Λ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exceptional local factor for the class recovered from the regular defect. -/
def epsilonFibre (f : tests00 B q X) (T : O.compact.Q →ₗ[ℂ] ℂ)
    (P : V →L[ℝ] E) (away : HeightFibre E) : OrbitalFibre E where
  U := V
  Λ := Λ
  G := G
  D := D
  ι := J
  O := O
  x := epsilon (leviChart O) B q X S I IE f
  T := T
  P := P
  away := away

theorem rapid_epsilonFibre (f : tests00 B q X) (T : O.compact.Q →ₗ[ℂ] ℂ)
    (P : V →L[ℝ] E) (away : HeightFibre E)
    {Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c))}
    (hc : IsCuspidalOn O R.height Ind (epsilon (leviChart O) B q X S I IE f))
    (hs : IsSchwartzClass O χ (epsilon (leviChart O) B q X S I IE f))
    (ht : T ∈ Submodule.span ℂ χ ⊔ (inducedKernel O Ind).dualAnnihilator) :
    let A := epsilonFibre O B q X S I IE f T P away
    A.T ∈ rapidCharacters A.O A.x :=
  rapid_mod_induced O R.loc R.factor hc hs ht

end Langlands.Stabilization.Ordinary.Spectral
