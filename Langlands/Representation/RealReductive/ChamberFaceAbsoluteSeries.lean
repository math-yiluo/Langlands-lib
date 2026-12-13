import Langlands.Analysis.HolomorphicParameterAbsoluteSeries
import Langlands.Representation.RealReductive.ChamberFaceAmplitudeGrowth

/-! # Absolute active-coordinate series on a face tube -/

noncomputable section

open Set
open scoped Classical
open Langlands.Analysis

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {I E : Type u} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "Δ" => P.simpleRestrictedRoots

variable (S : Set P.simpleRestrictedRoots) [DecidableEq S]
variable {a : I ⊕ P.simpleRestrictedRoots → ℝ} {δ : ℝ}
  {A : I ⊕ P.simpleRestrictedRoots → (P.simpleRestrictedRoots → ℂ) → E →L[ℂ] E}

local notation "Params" => I ⊕ (Sᶜ : Set Δ)
local notation "U" => P.chamberFaceParameterDomain S a δ
local notation "V" => P.chamberFaceGermTube S a δ
local notation "faceSplit" => P.chamberFaceLogarithmicSplit (I := I) S
local notation "FaceSolutions" => P.chamberFaceContinuedSolutionSpace S a δ A

private def activeWeight (χ : S → ℂ) (m : ℕ) (i : S) : ℂ :=
  Complex.log (χ i) / (2 * Real.pi * Complex.I) - (m : ℂ)

/-- In the deep active coordinates, the continuation has an absolute logarithmic
series with holomorphic coefficients in all complementary and central coordinates.
The base exponents are logarithms of the period characters shifted by the pole orders. -/
def HasChamberFaceLogarithmicSeries (F : V → E) (s : S → ℝ) : Prop :=
  ∃ (J : Finset (S → ℂ)) (m : J → ℕ) (d : J → S → ℕ)
      (c : J → (S → ℕ) → (S → ℕ) → (Params → ℂ) → E),
    (∀ χ : J, ∀ i, (χ : S → ℂ) i ≠ 0) ∧ (∀ χ k n, DifferentiableOn ℂ (c χ k n) U) ∧
      ∀ (p : Params → ℂ), p ∈ U → ∀ (w : S → ℂ), w ∈ logarithmicDomain s →
        ∃ hz : (faceSplit).symm (p, w) ∈ V,
          let term (j : J × (S → ℕ)) :=
            logarithmicSeriesTerm (activeWeight P S j.1 (m j.1)) (d j.1)
              (fun k n => c j.1 k n p) j.2 w
          HasSum term (F ⟨_, hz⟩) ∧ Summable (fun j => ‖term j‖)

/-- The active series has a summable majorant at each fixed logarithmic point,
uniform over each parameter set in the specified collection. -/
def HasChamberFaceLogarithmicSeriesOn (F : V → E) (s : S → ℝ)
    (𝒦 : Set (Set (Params → ℂ))) : Prop :=
  ∃ (J : Finset (S → ℂ)) (m : J → ℕ) (d : J → S → ℕ)
      (c : J → (S → ℕ) → (S → ℕ) → (Params → ℂ) → E),
    (∀ χ : J, ∀ i, (χ : S → ℂ) i ≠ 0) ∧ (∀ χ k n, DifferentiableOn ℂ (c χ k n) U) ∧
      (∀ (p : Params → ℂ), p ∈ U → ∀ (w : S → ℂ), w ∈ logarithmicDomain s →
        ∃ hz : (faceSplit).symm (p, w) ∈ V,
          let term (j : J × (S → ℕ)) :=
            logarithmicSeriesTerm (activeWeight P S j.1 (m j.1)) (d j.1)
              (fun k n => c j.1 k n p) j.2 w
          HasSum term (F ⟨_, hz⟩) ∧ Summable (fun j => ‖term j‖)) ∧
      ∀ K ∈ 𝒦, ∀ w ∈ logarithmicDomain s,
        HasSummableMajorantOn K (fun (j : J × (S → ℕ)) p =>
          logarithmicSeriesTerm (activeWeight P S j.1 (m j.1)) (d j.1)
            (fun k n => c j.1 k n p) j.2 w)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]

local instance faceSeriesSolutionAddCommGroup : AddCommGroup FaceSolutions :=
  Submodule.addCommGroup _

set_option maxHeartbeats 800000 in
/-- The continuation on a chamber face tube admits a series on every smaller
active logarithmic domain, with coefficients holomorphic on the face parameter domain. -/
theorem hasChamberFaceLogarithmicSeriesOn_of_continuation (hδ : 0 < δ)
    (ha : ∀ j ∈ S, a (Sum.inr j) < -P.chamberFaceDepth)
    (hn : ∀ j ∉ S, a (Sum.inr j) ≤ 0)
    (hA : ∀ i, ContinuousOn (A i) {z | ‖z‖ < 1}) (F : FaceSolutions)
    {s : S → ℝ} (hs : ∀ i, s i < -P.chamberFaceDepth) :
    P.HasChamberFaceLogarithmicSeriesOn S F.val.2 s {K | K ⊆ U ∧ IsCompact K} := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let : FiniteDimensional ℂ FaceSolutions :=
    P.finiteDimensional_chamberFaceContinuedSolutionSpace S hδ ha hn hA
  let T := P.chamberFaceBasicPeriod S (a := a) hδ A
  obtain ⟨f, hf, hF⟩ := exists_periodJointBlock_decomposition T
    (P.chamberFaceBasicPeriod_commute S hδ A) F
  have hne (χ : f.support) : periodJointBlock T χ ≠ ⊥ := by
    intro hbot
    exact Finsupp.mem_support_iff.mp χ.property
      (by simpa only [hbot, Submodule.mem_bot] using hf χ)
  have hblock (χ : f.support) :
      ∃ (m : ℕ) (d : S → ℕ) (c : (S → ℕ) → (S → ℕ) → (Params → ℂ) → E),
        (∀ k n, DifferentiableOn ℂ (c k n) U) ∧
          (∀ p ∈ U, ∀ w ∈ logarithmicDomain s, ∀ hz : (faceSplit).symm (p, w) ∈ V,
            let term (n : S → ℕ) :=
              logarithmicSeriesTerm (activeWeight P S χ m) d (fun k j => c k j p) n w
            HasSum term ((f χ).val.2 ⟨_, hz⟩) ∧ Summable (fun n => ‖term n‖)) ∧
          ∀ K ⊆ U, IsCompact K → ∀ w ∈ logarithmicDomain s,
            HasSummableMajorantOn K (fun n p =>
              logarithmicSeriesTerm (activeWeight P S χ m) d (fun k j => c k j p) n w) := by
    obtain ⟨_, d, N, hc, v, φ, m, Q, hφ, hN, hQ, hclear⟩ :=
      P.exists_chamberFaceClearedMonodromyAmplitude S hδ hn hA (hne χ) ⟨f χ, hf χ⟩ hs
    let ev (q : (Params → ℂ) × (S → ℂ)) :=
      holomorphicContinuationEvaluation φ ((faceSplit).symm q)
    have hform := hasLogarithmicParameterExponentialPolynomialForm_of_clearedAmplitude
      hc hN v (ev := ev) hQ hclear
    obtain ⟨c, hc', h, hmaj⟩ := hform.exists_normalSeries (P.isOpen_chamberFaceParameterDomain S a δ)
    refine ⟨m, d, c, hc', (fun p hp w hw hz => ?_), hmaj⟩
    have hval : ev (p, w) v = (f χ).val.2 ⟨_, hz⟩ := by
      change holomorphicContinuationEvaluation φ ((faceSplit).symm (p, w)) v = _
      rw [holomorphicContinuationEvaluation_apply φ hz, hφ]
    change HasSum _ _ ∧ Summable _
    have hweight : activeWeight P S χ m =
        (fun i => Complex.log (χ.val i) / (2 * Real.pi * Complex.I) - (m : ℂ)) := rfl
    rw [hweight]
    simpa only [hval] using h p hp w hw
  choose m d c hc hcs hmaj using hblock
  refine ⟨f.support, m, d, c, ?_, hc, (fun p hp w hw => ?_), ?_⟩
  · intro χ i
    exact periodJointBlock_eigenvalue_ne_zero T χ
      (P.chamberFaceBasicPeriod_injective S hδ A i) (hne χ)
  swap
  ·
    intro K hK w hw
    choose b hb hbound using fun χ => hmaj χ K hK.1 hK.2 w hw
    refine ⟨fun j => ‖b j.1 j.2‖, ?_, fun j p hp =>
      (hbound j.1 j.2 p hp).trans (Real.le_norm_self _)⟩
    exact (summable_prod_of_nonneg fun _ => norm_nonneg _).2
      ⟨fun χ => (hb χ).norm, (hasSum_fintype _).summable⟩
  let z := (faceSplit).symm (p, w)
  have hz : z ∈ V := by
    rw [P.mem_chamberFaceGermTube_iff_logarithmicSplit S hδ, (faceSplit).apply_symm_apply]
    exact ⟨hp, fun i => (hw i).trans (hs i)⟩
  let term (j : f.support × (S → ℕ)) :=
    logarithmicSeriesTerm (activeWeight P S j.1 (m j.1)) (d j.1) (fun k n => c j.1 k n p) j.2 w
  have habs : Summable fun j => ‖term j‖ :=
    (summable_prod_of_nonneg fun j => norm_nonneg (term j)).2
      ⟨fun χ => (hcs χ p hp w hw hz).2, (hasSum_fintype _).summable⟩
  have hsum := habs.of_norm.hasSum
  have hfiber := hsum.prod_fiberwise (fun χ => (hcs χ p hp w hw hz).1)
  let ev : FaceSolutions →ₗ[ℂ] E :=
    (LinearMap.proj ⟨z, hz⟩).comp
      ((LinearMap.snd ℂ _ _).comp (P.chamberFaceContinuedSolutionSpace S a δ A).subtype)
  have hev : (∑ χ : f.support, ev (f χ)) = ev F := by
    rw [← hF, Finsupp.sum, map_sum]
    exact Finset.sum_coe_sort f.support (fun χ => ev (f χ))
  have htotal : HasSum (fun χ : f.support => ev (f χ)) (ev F) :=
    hev ▸ hasSum_fintype _
  have heq : ∑' j, term j = ev F := hfiber.unique htotal
  refine ⟨hz, ?_, habs⟩
  change HasSum term (ev F)
  rw [← heq]
  exact hsum

set_option maxHeartbeats 800000 in
/-- The continuation on a chamber face tube admits a series on every smaller
active logarithmic domain, with coefficients holomorphic on the face parameter domain. -/
theorem hasChamberFaceLogarithmicSeries_of_continuation (hδ : 0 < δ)
    (ha : ∀ j ∈ S, a (Sum.inr j) < -P.chamberFaceDepth)
    (hn : ∀ j ∉ S, a (Sum.inr j) ≤ 0)
    (hA : ∀ i, ContinuousOn (A i) {z | ‖z‖ < 1}) (F : FaceSolutions)
    {s : S → ℝ} (hs : ∀ i, s i < -P.chamberFaceDepth) :
    P.HasChamberFaceLogarithmicSeries S F.val.2 s := by
  obtain ⟨J, m, d, c, hχ, hc, hcs, _⟩ :=
    P.hasChamberFaceLogarithmicSeriesOn_of_continuation S hδ ha hn hA F hs
  exact ⟨J, m, d, c, hχ, hc, hcs⟩

end Langlands.RealReductive.ParabolicPair
