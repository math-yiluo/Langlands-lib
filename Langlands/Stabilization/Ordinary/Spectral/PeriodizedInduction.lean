import Langlands.Stabilization.Ordinary.Spectral.PeriodizedGerms
import Langlands.Stabilization.Local.EpsilonCuspidalProof
import Langlands.Stabilization.Local.Weighted.DescentGeometryProof
import Langlands.Stabilization.Local.Weighted.EndoscopicInductionProof

/-! # Induced geometric distributions under central translation -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

open Filter MeasureTheory Langlands.Hecke Langlands.HarmonicAnalysis
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Local.Epsilon Langlands.Stabilization.Local.EpsilonSchwartz
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Ordinary.Spectral

universe m n z y e b l

/-- A constant term on compact orbital classes and the class parameters
on its target. Properness is imposed through `ProperDescent`. -/
structure InducingLevi (M : LeviChart.{m,z,n}) where
  R : LeviChart.{m,z,n}
  Y : Type y
  [top : TopologicalSpace Y]
  p : R.Index → Y
  c : M.orb.compact.Q →ₗ[ℂ] R.orb.compact.Q

attribute [instance] InducingLevi.top

section Induction

variable {M : LeviChart.{m,z,n}} {B : Tests.{m,n}} {J : Type*}
  (F : J → InducingLevi.{m,n,z,y} M)
  {I IE : Dist M.orb.compact →ₗ[ℂ] Dist B}

/-- Finite sums of inductions of geometric distributions. -/
def inducedSpan : Submodule ℂ (Dist M.orb.compact) :=
  ⨆ j, (supportedOn (F j).R.orb.compact (F j).p Set.univ).map (F j).c.dualMap

/-- The specified constant term occurs in a proper descent diagram. -/
def InducingLevi.HasDescent (D : InducingLevi.{m,n,z,y} M)
    (I IE : Dist M.orb.compact →ₗ[ℂ] Dist B) : Prop :=
  ∃ (A : Type e) (_ : NormedAddCommGroup A) (_ : InnerProductSpace ℝ A)
    (_ : FiniteDimensional ℝ A) (W : Type b) (_ : Group W) (_ : TopologicalSpace W)
    (ι κ Λ : Type l) (_ : Fintype ι) (_ : Fintype κ) (_ : Fintype Λ)
    (S : ProperDescent M D.R B D.p I IE A W ι κ Λ), S.c = D.c

theorem inducedSpan_le_ker (hd : ∀ j, (F j).HasDescent I IE) :
    inducedSpan F ≤ LinearMap.ker (IE - I) := by
  refine iSup_le fun j => ?_
  obtain ⟨A, _, _, _, W, _, _, ι, κ, Λ, _, _, _, S, he⟩ := hd j
  rintro _ ⟨τ, hτ, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, ← he]
  exact S.induced endoscopicInductionLaws descentGeometryLaws hτ

end Induction

variable {G : Type m} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type n} {Z : Subgroup G} [SMul Z ι]
  {Y : Type*} [TopologicalSpace Y] {p : ι → Y}

theorem OrbitalTranslation.supportedOn_pullback
    {A : Type*} [AddCommGroup A] {D : HeightChart G A} {O : OrbitalChart D ι}
    (H : OrbitalTranslation O Z) (z : Z)
    (ht : ∀ c, ∃ d, Tendsto (fun i => z • i) (classFilter p c) (classFilter p d)) :
    supportedOn O.compact p Set.univ ≤
      (supportedOn O.compact p Set.univ).comap (H.pullback z).dualMap := by
  refine iSup_le fun c τ hτ => ?_
  obtain ⟨d, hd⟩ := ht c.val
  exact (le_iSup (fun y : (Set.univ : Set Y) => geometricAt O.compact (classFilter p y.val))
    ⟨d, Set.mem_univ d⟩) (H.germ_pullback z hd ⟨τ, hτ⟩)

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {E : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : AddSubgroup E}
  {D : HeightChart G L} {O : OrbitalChart D ι}
  (H : OrbitalTranslation O Z) {J : Type*}
  (F : J → InducingLevi.{m,n,z,y} (leviChart O))

/-- Each ambient translation comes from a translation on the inducing
Levi which preserves class germs and commutes with the constant term. -/
def InducingLevi.Intertwines (N : InducingLevi.{m,n,z,y} (leviChart O))
    (H : OrbitalTranslation O Z) : Prop :=
  ∀ z : Z, ∃ (Z' : Subgroup N.R.G) (_ : SMul Z' N.R.Index)
    (K : OrbitalTranslation N.R.orb Z') (w : Z'),
    (∀ c, ∃ d, Tendsto (fun i => w • i) (classFilter N.p c) (classFilter N.p d)) ∧
    ∀ x, N.c (H.pullback z x) = K.pullback w (N.c x)

theorem inducedSpan_pullback (ht : ∀ j, (F j).Intertwines H) (z : Z) :
    inducedSpan F ≤ (inducedSpan F).comap (H.pullback z).dualMap := by
  refine iSup_le fun j => ?_
  rintro _ ⟨τ, hτ, rfl⟩
  obtain ⟨Z', _, K, w, hk, he⟩ := ht j z
  apply (le_iSup (fun k => (supportedOn (F k).R.orb.compact (F k).p Set.univ).map
    (F k).c.dualMap) j)
  refine ⟨(K.pullback w).dualMap τ, K.supportedOn_pullback w hk hτ, ?_⟩
  apply LinearMap.ext
  intro x
  exact congrArg τ (he x).symm

variable [Z.Normal] [MeasurableSpace Z] [BorelSpace Z] (ω : SmoothUnitaryCharacter Z)
  (dz : Measure Z) [dz.IsHaarMeasure] (hZ : IsClosed (Z : Set G)) (hc : Z ≤ Subgroup.center G)
  (hD : ∀ b : L, IsCompact ((Z : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))
  {B : Tests.{m,n}} {A : Type*} [TopologicalSpace A] {R : Parameters (leviChart O) p}
  {q : B.Index → A} {X : Set A} {V : Set ι}
  {I IE : Dist O.compact →ₗ[ℂ] Dist B}
  {θ : B.Q →ₗ[ℂ] O.almost.Q} {ε : tests00 B q X →ₗ[ℂ] O.almost.Q}
  (temp : Set (O.compact.Q →ₗ[ℂ] ℂ))
  (hε : Realizes (leviChart O) B p q X V I IE R θ ε)
  (hθ : ∀ f : tests00 B q X, θ f.val ∈ periodizableClasses O ω temp)

theorem cuspidal_of_properDescent (f : tests00 B q X)
    (ht : ∀ (c : Y) (z : Z), ∃ d, Tendsto (fun i => z • i) (classFilter p c) (classFilter p d))
    (hd : ∀ j, (F j).HasDescent I IE) (hi : ∀ j, (F j).Intertwines H)
    {Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c))}
    (hInd : ∀ c, ∀ τ ∈ Ind c, τ.val ∈ inducedSpan F) :
    IsCuspidalOn O R.height Ind (centralToAlmost O Z ω.toMonoidHom
      (periodizedEpsilon O ω temp H dz hZ hc hD hε hθ f)) := by
  apply cuspidal_periodizedEpsilon H R ω dz hZ hc hD temp hε hθ f ht
  intro c τ hτ z
  have h := inducedSpan_le_ker F hd (inducedSpan_pullback H F hi z (hInd c τ hτ))
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h
  exact DFunLike.congr_fun h f.val

end Langlands.Stabilization.Ordinary.Spectral
