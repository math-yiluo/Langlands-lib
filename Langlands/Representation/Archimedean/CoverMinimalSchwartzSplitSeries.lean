import Langlands.Analysis.CompactFiniteConvolution
import Langlands.Representation.Archimedean.CoverMinimalSchwartzSmoothingBounds
import Langlands.Representation.Archimedean.CoverMinimalSchwartzSplitBounds
import Langlands.Representation.Archimedean.CoverMinimalSchwartzSplitHolomorphy
import Langlands.Representation.Archimedean.CoverSchwartzOperatorSeries

/-! # The Schwartz series for the minimal split operators -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair.CoverMinimalHolomorphicSplitData

open Langlands.Analysis Langlands.Analysis.Meromorphic Langlands.Archimedean
  MeasureTheory MeasureTheory.Measure Set
open scoped CompactlySupported Manifold _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (σ : P.coverM p →* (V →L[ℂ] V))
  [LocallyCompactSpace (P.coverContractingParabolic p)]
  [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableMul E]
  [MeasurableSpace (P.CoverCompactQuotient p)] [MeasurableSpace P.oppositePair.nilradicalLieSpace]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [Measure.IsMulLeftInvariant μ]
  [CompactSpace (R.coverMaximalCompact p)] (κ : Measure (R.coverMaximalCompact p))
  [IsHaarMeasure κ] [Measure.IsMulRightInvariant κ]
  {d : ℕ} (b : Module.Basis (Fin d) ℝ R.realKAlgebra)
  {Q : Set P.ComplexDual} (D : P.CoverMinimalHolomorphicSplitData p hp hP σ κ b Q)

local notation "K" => R.coverMaximalCompact p
local notation "X" => InducedFamilyCompactPicture p P σ
local notation "S" => CoverSchwartzSpace R p μ
local notation "ι" => P.compactSmoothToContinuousMap p σ
local notation "J" => inducedFamilyToCompactSmooth p hp P σ
local notation "C" => schwartzCorrection P p hp hP σ μ κ b D
local notation "I" => P.coverMinimalSchwartzIntegratedAction p hp hP μ
local notation "U" => interior (CoverMinimalHolomorphicSplitData.neighborhood D)
local notation "O" => coverSchwartzOrbitDerivative R p μ
local notation "L" => coverSchwartzDerivativeCLM R p μ

set_option synthInstance.maxHeartbeats 120000 in
/-- The arbitrary geometric decay of the compact residuals dominates
the growth of every fixed Schwartz coordinate of the split averages. -/
theorem exists_bounds_schwartzCorrection (f : P.ComplexDual → S)
    (hf : CoverSchwartzFamilyBoundedOn R p μ f D.neighborhood)
    (w : List (R.lieAlgebra ⊕ R.lieAlgebra)) (m : ℕ) :
    ∃ a : X → ℝ, Continuous a ∧ ∀ ν ∈ D.neighborhood, ∀ n u,
      (∀ y, ‖O (C f ν n u) w y‖ ≤ (1 / 2 : ℝ) ^ n * a u) ∧
      ‖L w m (C f ν n u)‖ ≤ (1 / 2 : ℝ) ^ n * a u := by
  obtain ⟨A, hA, B, hB, hsplit⟩ :=
    P.exists_coverMinimalSchwartzSplitAverage_bounds p hp hP μ κ
      D.isCompact_neighborhood D.seed D.power D.scalarLowerBound_pos D.scalar_bound f hf w m
  let r : ℝ := (2 * B)⁻¹
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hr : 0 < r := inv_pos.mpr (by positivity)
  have hr₁ : r ≤ 1 := (inv_le_one₀ (by positivity : 0 < 2 * B)).2 (by linarith)
  have hBr : B * r = 1 / 2 := by
    dsimp [r]
    field_simp [hBpos.ne']
  obtain ⟨k, M, _, hres⟩ := exists_norm_residual_le P p hp hP σ κ b D hr hr₁
  let q := P.compactSmoothLeftSeminorm p σ hp b k
  let a (u : X) := (A * M) * q (J u)
  refine ⟨a, (continuous_inducedFamilyCompactLeftSeminorm p hp P σ b k).const_mul _, ?_⟩
  intro ν hν n u
  let v := ι (residual P p hp hP σ κ b D ν n (J u))
  have hnorm : A * B ^ n * ‖v‖ ≤ (1 / 2 : ℝ) ^ n * a u := calc
    _ ≤ A * B ^ n * (M * r ^ n * q (J u)) :=
      mul_le_mul_of_nonneg_left (hres ν hν n (J u)) (by positivity)
    _ = _ := by rw [← hBr, mul_pow]; dsimp [a]; ring
  obtain ⟨ho, hl⟩ := hsplit ν hν n v
  exact ⟨fun y => (ho y).trans hnorm, hl.trans hnorm⟩

/-- A solution of the integrated equation for the chosen minimal compact generator. -/
structure SchwartzSplitSolution where
  preimage : P.ComplexDual → X →L[ℂ] S
  continuousOn_preimage :
    ContinuousOn (fun x : P.ComplexDual × X => preimage x.1 x.2) (U ×ˢ univ)
  holomorphicOn_preimage : ∀ u : X, IsHolomorphicOn 𝓘(ℂ, P.ComplexDual) (fun ν => preimage ν u) U
  integrated_preimage : ∀ ν ∈ U, ∀ u : X, I ν D.generator (preimage ν u) = ι (J u)

variable [Measure.IsOpenPosMeasure μ] [Measure.IsInvInvariant κ] [FiniteDimensional ℂ V]

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Smoothing the compact generator and summing the split corrections solves
the integrated equation throughout the interior of the compact neighborhood. -/
theorem nonempty_schwartzSplitSolution :
    Nonempty (SchwartzSplitSolution P p hp hP σ μ κ b D) := by
  obtain ⟨ψ, hfix, hproj, hdim⟩ :=
    exists_compactLeftConvolution_projection κ D.generator D.generator_finiteOrbit
  let proj := compactLeftConvolution (E := V) κ ψ
  let : FiniteDimensional ℂ proj.toLinearMap.range := hdim
  obtain ⟨φ, hφ, hUnit⟩ :=
    P.exists_coverMinimalSchwartzSmoothingBump p hp hP μ κ ψ hproj D.isCompact_neighborhood
  let f := P.coverMinimalSchwartzSmoothingTest p hp hP μ (V := V) κ ψ φ hφ
  let Λ (ν : P.ComplexDual) :=
    (P.coverMinimalCompressedAction p hp hP proj μ (φ : C(E, ℂ)) φ.hasCompactSupport ν).toLinearMap
  have hΩ : U ⊆ U ∩ {ν | IsUnit (Λ ν)} :=
    fun _ hν => ⟨hν, hUnit (interior_subset hν)⟩
  have hreg (n : ℕ) :
      ContinuousOn (fun x : P.ComplexDual × X => C f x.1 n x.2) (U ×ˢ univ) ∧
      ∀ u : X, IsHolomorphicOn 𝓘(ℂ, P.ComplexDual) (fun ν => C f ν n u) U := by
    have h := regularity_schwartzCorrection_smoothingTest P p hp hP σ μ κ b D κ ψ φ hφ n
    exact ⟨h.1.mono fun _ hx => ⟨hΩ hx.1, hx.2⟩, fun u ℓ => (h.2 u ℓ).mono hΩ⟩
  have hf : CoverSchwartzFamilyBoundedOn R p μ f D.neighborhood :=
    P.coverSchwartzFamilyBoundedOn_coverMinimalSchwartzSmoothingTest p hp hP μ (V := V)
      κ ψ φ hφ D.isCompact_neighborhood hUnit
  have hbound (w : List (R.lieAlgebra ⊕ R.lieAlgebra)) (m : ℕ) :
      ∃ a : X → ℝ, Continuous a ∧ ∀ ν ∈ U, ∀ n u,
        (∀ y, ‖O (C f ν n u) w y‖ ≤ (1 / 2 : ℝ) ^ n * a u) ∧
        ‖L w m (C f ν n u)‖ ≤ (1 / 2 : ℝ) ^ n * a u := by
    obtain ⟨a, ha, h⟩ := exists_bounds_schwartzCorrection P p hp hP σ μ κ b D f hf w m
    exact ⟨a, ha, fun ν hν => h ν (interior_subset hν)⟩
  have hOpen : IsOpen U := isOpen_interior
  obtain ⟨F, hFcont, hFhol, hF⟩ := exists_hasSum_coverSchwartzOperatorSeries R p μ
    hOpen (r := 1 / 2) (by norm_num) (by norm_num)
    (fun n ν => C f ν n) (fun n => (hreg n).1) (fun n => (hreg n).2) hbound
  refine ⟨⟨F, hFcont, hFhol, fun ν hν u => ?_⟩⟩
  let ξ := D.inducedGenerator ν
  let v : proj.toLinearMap.range := ⟨D.generator, ⟨D.generator, hfix⟩⟩
  have hξ (k : K) : ξ.val (k : E) = v.val k := D.restrict_inducedGenerator ν k
  have hfixed : I ν D.generator (f ν) = D.generator := by
    ext k
    have hi := P.coverMinimalSchwartzIntegratedAction_apply_induced p hp hP μ ν σ ξ
      D.generator (D.restrict_inducedGenerator ν) (f ν) k
    have ht := P.coverMinimalSchwartzSmoothingTest_integrated_induced p hp hP μ κ ψ φ hφ ν
      (hUnit (interior_subset hν)) v σ ξ hξ k
    exact hi.2.trans (ht.2.trans (D.restrict_inducedGenerator ν k))
  let c := P.coverMinimalSmoothingTest p hp hP μ (V := V) κ ψ φ ν
  have hcorrection (n : ℕ) :
      I ν D.generator (C f ν n u) =
        P.coverSplitApproximateIdentity p hp hP κ ξ D.seed D.power (n : ℝ)
          (ι (residual P p hp hP σ κ b D ν n (J u))) :=
    P.coverMinimalSchwartzSplitAverage_integrated p hp hP μ κ ξ D.generator
      (D.restrict_inducedGenerator ν) (f ν) c
      (P.coe_coverMinimalSchwartzSmoothingTest p hp hP μ (V := V) κ ψ φ hφ ν) hfixed
      D.seed D.power (n : ℝ) _
  apply ((hF ν hν u).mapL (I ν D.generator)).unique
  simp_rw [hcorrection]
  exact hasSum_split_residual P p hp hP σ κ b D (interior_subset hν) (J u)

end Langlands.RealReductive.ParabolicPair.CoverMinimalHolomorphicSplitData
