import Langlands.Covering.KazhdanPatterson.KPInterpolatedCellTest
import Langlands.Covering.KazhdanPatterson.KPSectionCellLattice

/-! # Interpolating spherical values by matched regular cells -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open BaseChange Unramified CharZeroLocalField Hecke.TestFunction HarmonicAnalysis HarmonicAnalysis.Distribution
open _root_.MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
open private weighted_apply from Langlands.Covering.KazhdanPatterson.KPInterpolatedCellTest
open private exists_oppositeTuple from Langlands.BaseChange.WeylSphericalTraceReplacement
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {k : ℕ}

/-- Evaluation on multisets whose ordered projections distinguish a single
spherical parameter, or are all zero in the nonspherical case. -/
def IsKPSectionInterpolation (s : Set (Fin k → ℂˣ)) (b : Option (Eigenvalues k) → ℂ)
    (a : StrictWeight k →₀ ℂ) : Prop :=
  ∀ (m : Multiset (Fin k → ℂˣ)) (_ : ∀ x ∈ m, x ∈ s) (t : Option (Eigenvalues k)),
    (∀ z, IsOppositeWeightOrder z → kpCellProjection z m =
      if t = some (Eigenvalues.ofTuple z) then 1 else 0) →
    ∑ w ∈ a.support, a w * kpCellCharacterSum m w = b t

theorem exists_kpSectionInterpolation {s : Set (Fin k → ℂˣ)} (hs : s.Finite)
    (b : Option (Eigenvalues k) → ℂ) (hb : b none = 0) :
    ∃ a, IsKPSectionInterpolation s b a := by
  choose z hz ho using (fun t : Eigenvalues k => exists_oppositeTuple t)
  choose a ha using (fun t => exists_kpCellInterpolation hs (z t))
  let u := (hs.image Eigenvalues.ofTuple).toFinset
  refine ⟨∑ t ∈ u, b (some t) • a t, ?_⟩
  intro m hm t ht
  let L := Finsupp.linearCombination ℂ (kpCellCharacterSum m)
  have he (x) : L (a x) = if t = some x then 1 else 0 := by
    change ∑ w ∈ (a x).support, a x w * kpCellCharacterSum m w = _
    rw [ha x m hm, ht (z x) (ho x), hz]
  change L _ = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, he, mul_ite, mul_one, mul_zero]
  cases t with
  | none => simp [hb]
  | some t =>
    have hmem : z t ∈ m := by
      by_contra h
      have h1 := ht (z t) (ho t)
      simp [hz, kpCellProjection, Multiset.count_eq_zero.mpr h] at h1
    have hu : t ∈ u := (hs.image Eigenvalues.ofTuple).mem_toFinset.mpr ⟨_, hm _ hmem, hz t⟩
    simp [hu]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hσ : ∀ t u : Fin (r+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  [Fintype (rootsOfUnity n F)] (ε : rootsOfUnity n F →* ℂˣ)
  (ϖ : Fˣ) (a : StrictWeight (r+1) →₀ ℂ)
local notation "G" => GeneralLinear (r + 1) F
local notation "I" => (singletons (r+1)).leviCongruenceOpenSubgroup F

/-- The power section test with the same strict weight coefficients as the
ordinary interpolated test. -/
def kpSectionInterpolatedTest : letI := D.topology; SchwartzBruhat σ.Extension := by
  let _ := D.topology
  exact ∑ w ∈ a.support, a w • kpSectionCellTest σ D H c ε (uniformizerDiagonal ϖ w.val)

theorem kpSectionInterpolatedTest_anti : letI := D.topology
    IsAntiGenuine (inl σ) ε (kpSectionInterpolatedTest σ D H c ε ϖ a) := by
  let _ := D.topology
  intro z x
  unfold kpSectionInterpolatedTest
  rw [weighted_apply, weighted_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [kpSectionCellTest_anti, mul_left_comm]

theorem kpSectionInterpolatedTest_match [NeZero n] (hn : (n : F) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hκ : ∀ t u : Fin (r+1) → Fˣ, κ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (E : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (hE : IsKPNormalizedIntegralSplitData _ E hn) (hnp : n.Coprime (residueChar F))
    (hϖ : ValuativeRel.valuation F (ϖ : F) < 1) :
    letI := E.topology
    KPStarOrbitalMatch hn κ H c (kpInterpolatedCellTest ϖ a) (kpSectionInterpolatedTest _ E H c ε ϖ a) := by
  let _ := E.topology
  apply kpHeckeIntegralIdentity_of_pointwise
  intro x _
  unfold kpSectionInterpolatedTest kpInterpolatedCellTest
  rw [weighted_apply, weighted_apply, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  have ha := kpCell_strict hϖ w
  rw [mul_left_comm _ (a w), mul_left_comm _ (a w) (kpRegularCellTest _ x)]
  congr 1
  rw [kpRegularCellTest_normalized ha, kpSectionCellTest_star H c ε hn hζ κ hH hκ E hE hnp ha]
  by_cases hx : x ∈ kpRegularCell (uniformizerDiagonal ϖ w.val)
  · have hp := (pow_mem_kpRegularCell_iff ha (NeZero.pos n)).mpr hx
    have hs : StrictMono (fun i => ValuativeRel.valuation F
        (((uniformizerDiagonal ϖ w.val) ^ n) i : F)) := by
      intro i j hij
      simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
      exact pow_lt_pow_left₀ (ha hij) zero_le (NeZero.ne n)
    rw [← kpRegularCell_weyl hs hp,
      mul_inv_cancel_left₀ (kpWeylFactor_regular (kpRegularCell_regular hs hp)).1]
  rw [Set.indicator_of_notMem hx, mul_zero, mul_zero]

variable {ϖ a} {s : Set (Fin (r+1) → ℂˣ)} {b : Option (Eigenvalues (r+1)) → ℂ}

private theorem section_trace_sum {X : Type} [TopologicalSpace X]
    (ha : IsKPSectionInterpolation s b a) (T : Distribution X)
    (f : StrictWeight (r+1) → SchwartzBruhat X) (d : ℂ) (m : Multiset (Fin (r+1) → ℂˣ))
    (hm : ∀ x ∈ m, x ∈ s) (t : Option (Eigenvalues (r+1)))
    (ht : ∀ z, IsOppositeWeightOrder z → kpCellProjection z m =
      if t = some (Eigenvalues.ofTuple z) then 1 else 0)
    (hf : ∀ w, T (f w) = d * kpCellCharacterSum m w) :
    T (∑ w ∈ a.support, a w • f w) = d * b t := by
  rw [← ha m hm t ht, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_smul, smul_eq_mul, hf, mul_left_comm]

theorem IsKPSectionInterpolation.linear_trace (ha : IsKPSectionInterpolation s b a)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (hϖ : ValuativeRel.valuation F (ϖ : F) < 1) (π : Representation ℂ G V) (hπ : IsAdmissible π)
    (hm : ∀ x ∈ kpCellExponents hϖ π hπ, x ∈ s) (t : Option (Eigenvalues (r+1)))
    (ht : ∀ z, IsOppositeWeightOrder z → kpCellProjection z (kpCellExponents hϖ π hπ) =
      if t = some (Eigenvalues.ofTuple z) then 1 else 0) :
    Character.distribution μ π hπ (kpInterpolatedCellTest ϖ a) =
      (μ.real (I : Set G) : ℂ) * b t :=
  section_trace_sum ha _ (fun w => kpRegularCellTest (uniformizerDiagonal ϖ w.val)) _ _ hm t ht
    (kpRegularCell_expansion μ hϖ π hπ)

theorem IsKPSectionInterpolation.cover_trace (ha : IsKPSectionInterpolation s b a)
    (hn : (n : F) ≠ 0) (hD : (I).toSubgroup ≤ D.base.toSubgroup)
    (hnp : n.Coprime (residueChar F)) (hϖ : ValuativeRel.valuation F (ϖ : F) < 1)
    (π : Representation ℂ σ.Extension V) (hε : ∀ z x, π (inl σ z) x = (ε z : ℂ) • x) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (hπ : IsAdmissible π),
    let m := kpSectionCellExponents σ D H c hσ hn hD hnp hϖ π hπ
    (∀ x ∈ m, x ∈ s) → ∀ t : Option (Eigenvalues (r+1)),
    (∀ z, IsOppositeWeightOrder z → kpCellProjection z m =
      if t = some (Eigenvalues.ofTuple z) then 1 else 0) →
    Character.distribution μ π hπ (kpSectionInterpolatedTest σ D H c ε ϖ a) =
      (Fintype.card (rootsOfUnity n F) : ℂ) * (μ.real (D.liftSubgroup I : Set σ.Extension) : ℂ) * b t := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro _ _ μ _ hπ m hm t ht
  exact section_trace_sum ha _ (fun w => kpSectionCellTest σ D H c ε (uniformizerDiagonal ϖ w.val))
    _ m hm t ht (fun w => kpSectionCell_expansion σ D H c hσ hn hD hnp hϖ ε π hε w μ hπ)

end Langlands.KazhdanPatterson
