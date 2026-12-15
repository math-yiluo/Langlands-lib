import Langlands.Covering.KazhdanPatterson.KPCellInterpolation

/-! # Matched interpolated regular-cell tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open BaseChange CharZeroLocalField Hecke.TestFunction HarmonicAnalysis HarmonicAnalysis.Distribution
open _root_.MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) [Fintype (rootsOfUnity n F)] (ε : rootsOfUnity n F →* ℂˣ)
  (ϖ : Fˣ) (a : StrictWeight (r+1) →₀ ℂ)
local notation "G" => GeneralLinear (r + 1) F
set_option quotPrecheck false in
local notation "I" => (singletons (r+1)).leviCongruenceOpenSubgroup F

private theorem weighted_apply {X : Type} [TopologicalSpace X] {ι : Type}
    (b : ι →₀ ℂ) (f : ι → SchwartzBruhat X) (x : X) :
    (∑ w ∈ b.support, b w • f w : SchwartzBruhat X) x = ∑ w ∈ b.support, b w * f w x := by
  let L := (LinearMap.proj x).comp (schwartzBruhatSubmodule X).subtype
  change L _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun w _ => map_smul L (b w) (f w))

/-- A finite linear combination of ordinary normalized cells. -/
def kpInterpolatedCellTest : SchwartzBruhat G :=
  ∑ w ∈ a.support, a w • kpRegularCellTest (uniformizerDiagonal ϖ w.val)

/-- The same coefficients on the projected covered cells. -/
def kpInterpolatedCoverTest : letI := D.topology; SchwartzBruhat σ.Extension := by
  let := D.topology
  exact ∑ w ∈ a.support, a w • kpProjectedRegularCellTest σ D ε (uniformizerDiagonal ϖ w.val)

theorem kpInterpolatedCoverTest_anti : letI := D.topology
    IsAntiGenuine (inl σ) ε (kpInterpolatedCoverTest σ D ε ϖ a) := by
  let := D.topology
  intro z x
  unfold kpInterpolatedCoverTest
  rw [weighted_apply, weighted_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [kpProjectedRegularCellTest_anti, mul_left_comm]

theorem kpInterpolatedCellMatch (hn : (n : F) ≠ 0) (ho : Odd n)
    (hnp : n.Coprime (residueChar F)) (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (hD : (I).toSubgroup ≤ D.base.toSubgroup) (hϖ : ValuativeRel.valuation F (ϖ : F) < 1) :
    letI := D.topology
    KPStarOrbitalMatch hn κ H c (kpInterpolatedCellTest ϖ a) (kpInterpolatedCoverTest _ D ε ϖ a) := by
  let := D.topology
  apply kpHeckeIntegralIdentity_of_pointwise
  intro x _
  unfold kpInterpolatedCoverTest kpInterpolatedCellTest
  rw [weighted_apply, weighted_apply, Finset.mul_sum, Finset.mul_sum, kpTwistedStarMap_eq_power_of_odd hn ho]
  apply Finset.sum_congr rfl
  intro w _
  have hw := kpCell_strict hϖ w
  rw [mul_left_comm _ (a w), mul_left_comm _ (a w) (kpRegularCellTest _ x),
    kpProjectedRegularCellTest_power _ D ε hD hnp ho hw, kpRegularCellTest_normalized hw,
    kpCoveredRegularCellTest_normalized _ D ho hD hw]

variable {ϖ a} {s : Set (Fin (r+1) → ℂˣ)} {z : Fin (r+1) → ℂˣ}

private theorem interpolated_trace {X : Type} [TopologicalSpace X]
    (ha : IsKPCellInterpolation s z a) (T : Distribution X)
    (f : StrictWeight (r+1) → SchwartzBruhat X) (b : ℂ) (m : Multiset (Fin (r+1) → ℂˣ))
    (hm : ∀ x ∈ m, x ∈ s) (ht : ∀ w, T (f w) = b * kpCellCharacterSum m w) :
    T (∑ w ∈ a.support, a w • f w) = b * kpCellProjection z m := by
  rw [← ha m hm, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_smul, smul_eq_mul, ht, mul_left_comm]

theorem IsKPCellInterpolation.linear_trace (ha : IsKPCellInterpolation s z a)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (hϖ : ValuativeRel.valuation F (ϖ : F) < 1) (π : Representation ℂ G V) (hπ : IsAdmissible π)
    (hm : ∀ x ∈ kpCellExponents hϖ π hπ, x ∈ s) :
    Character.distribution μ π hπ (kpInterpolatedCellTest ϖ a) =
      (μ.real (I : Set G) : ℂ) * kpCellProjection z (kpCellExponents hϖ π hπ) :=
  interpolated_trace ha _ (fun w => kpRegularCellTest (uniformizerDiagonal ϖ w.val)) _ _ hm
    (kpRegularCell_expansion μ hϖ π hπ)

theorem IsKPCellInterpolation.cover_trace (ha : IsKPCellInterpolation s z a)
    (hn : (n : F) ≠ 0) (ho : Odd n) (hD : (I).toSubgroup ≤ D.base.toSubgroup)
    (hnp : n.Coprime (residueChar F)) (hϖ : ValuativeRel.valuation F (ϖ : F) < 1)
    (π : Representation ℂ σ.Extension V) (hε : ∀ z x, π (inl σ z) x = (ε z : ℂ) • x) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (hπ : IsAdmissible π),
    (∀ x ∈ kpCoveredCellExponents σ D hn ho hD hnp hϖ π hπ, x ∈ s) →
    Character.distribution μ π hπ (kpInterpolatedCoverTest σ D ε ϖ a) =
      (Fintype.card (rootsOfUnity n F) : ℂ) * (μ.real (D.liftSubgroup I : Set σ.Extension) : ℂ) *
        kpCellProjection z (kpCoveredCellExponents σ D hn ho hD hnp hϖ π hπ) := by
  let := D.topology
  let := D.isTopologicalGroup
  let := D.t2Space
  let := D.locallyCompactSpace
  let := D.totallyDisconnectedSpace
  intro _ _ μ _ hπ hm
  exact interpolated_trace ha _ (fun w => kpProjectedRegularCellTest σ D ε (uniformizerDiagonal ϖ w.val))
    _ _ hm (fun w => kpProjectedRegularCell_expansion σ D hn ho hD hnp hϖ ε π hε w μ hπ)

end Langlands.KazhdanPatterson
