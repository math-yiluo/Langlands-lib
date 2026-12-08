import Langlands.Representation.NormalizedIntertwining.CompactChartTranslation
import Langlands.Representation.NormalizedIntertwining.ParameterPolynomialCoordinates
import Langlands.Representation.NormalizedIntertwining.RegularEvalAnalytic
import Langlands.Representation.Plancherel.ContinuedIntertwiningCompactTest
import Langlands.Representation.Plancherel.RationalUnramifiedVectorCancellation
import Langlands.Representation.RankinSelberg.TwoBlockDeformationAnalysis
import Langlands.Representation.Shahidi.LeviJacquetTruncation

/-! # Polynomial compact integrals of flat sections -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory Plancherel Plancherel.UnramifiedOperatorFamily

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, uV} F.canonicalTopologicalData B)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance glTopologicalGroup : IsTopologicalGroup (GeneralLinear N F.Carrier) :=
  (T).generalLinearTopologicalGroup N

private def flatChartValue (v : induced T B π 0) (g : GeneralLinear N F.Carrier)
    (χ : ParameterCharacter T (Fin B.length)) : BlockTensor T B π :=
  compactChartTranslation π (Equiv.refl _) g χ (compactRestriction v) 1

private theorem flatChartValue_parameterPoint (v : induced T B π 0)
    (g : GeneralLinear N F.Carrier) (t : Fin B.length → ℂ) :
    flatChartValue π v g (parameterPoint T t) = inducedEval (extendParameter v t) g := by
  let w := extendParameter v t
  let eval (c : CompactChart T B π) :=
    compactChartTranslation π (Equiv.refl _) g (parameterPoint T t) c 1
  have hw : eval (compactRestriction w) = inducedEval w (1 * g) :=
    congrFun (compactChartTranslation_parameterPoint (π := π) (Equiv.refl _) g t w) 1
  exact (congrArg eval (compactRestriction_extendParameter v t).symm).trans
    (by simpa only [one_mul] using hw)

private theorem flatChartValue_isLocallyConstant (v : induced T B π 0) :
    IsLocallyConstant (flatChartValue π v) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro g
  let K := rightStabilizer v
  refine ⟨(g * ·) '' (K : Set (GeneralLinear N F.Carrier)),
    isOpenMap_mul_left g _ K.isOpen, ⟨1, K.one_mem, mul_one g⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  funext χ
  obtain ⟨t, rfl⟩ := parameterPoint_surjective T χ
  rw [flatChartValue_parameterPoint, flatChartValue_parameterPoint]
  exact inducedEval_extendParameter_mul v t hk g

private theorem flatChartValue_polynomial (v : induced T B π 0)
    (g : GeneralLinear N F.Carrier) :
    IsPolynomialOn Set.univ (fun χ => flatChartValue π v g χ.val) :=
  (compactChartTranslation_polynomial π (Equiv.refl _) g (compactRestriction v)).linearMap
    (LinearMap.proj (1 : maximalCompact T N))

set_option maxHeartbeats 850000 in
/-- Integrating a flat section against a locally constant scalar test over a
compact open set gives a regular function of the unramified characters. -/
theorem exists_truncatedFlatCoefficient_regular
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (S : Set X) (hS : IsCompact S) (hSo : IsOpen S)
    (v : induced T B π 0) (g : X → GeneralLinear N F.Carrier) (hg : Continuous g)
    (κ : X → ℂ) (hκ : IsLocallyConstant κ) (ℓ : BlockTensor T B π →ₗ[ℂ] ℂ) :
    ∃ b : RegularFunction T (Fin B.length), ∀ t : Fin B.length → ℂ,
      (∫ x in S, κ x * ℓ (inducedEval (extendParameter v t) (g x)) ∂μ) =
        regularEval T b t := by
  classical
  let Ω : Set (ParameterCharacter T (Fin B.length)) := Set.univ
  let u : X → Ω → ℂ :=
    S.indicator (fun x z => κ x * ℓ (flatChartValue π v (g x) z.val))
  have hflat := (flatChartValue_isLocallyConstant π v).comp_continuous hg
  have hloc : IsLocallyConstant u := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨U, hUo, hxU, hU⟩ := (IsLocallyConstant.iff_exists_open _).mp hκ x
      obtain ⟨W, hWo, hxW, hW⟩ := (IsLocallyConstant.iff_exists_open _).mp hflat x
      refine ⟨S ∩ (U ∩ W), hSo.inter (hUo.inter hWo), ⟨hx, hxU, hxW⟩, ?_⟩
      intro y hy
      dsimp only [u]
      rw [Set.indicator_of_mem hy.1, Set.indicator_of_mem hx]
      have hWy := hW y hy.2.2
      change flatChartValue π v (g y) = flatChartValue π v (g x) at hWy
      rw [hU y hy.2.1, hWy]
    · refine ⟨Sᶜ, hS.isClosed.isOpen_compl, hx, ?_⟩
      intro y hy
      dsimp only [u]
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
  have hsupp : HasCompactSupport u :=
    HasCompactSupport.intro hS fun x hx => Set.indicator_of_notMem hx _
  have hpoly (x : X) : IsPolynomialOn Ω (u x) := by
    by_cases hx : x ∈ S
    · dsimp only [u]
      rw [Set.indicator_of_mem hx]
      exact ((flatChartValue_polynomial π v (g x)).linearMap ℓ).linearMap
        (κ x • LinearMap.id)
    · dsimp only [u]
      rw [Set.indicator_of_notMem hx]
      exact ⟨0, Fin.elim0, Fin.elim0, fun _ => by simp⟩
  obtain ⟨b, hb⟩ := (isPolynomialOn_scalar_iff _).mp
    (isPolynomialOn_compactParametricIntegral μ u hloc hsupp hpoly)
  refine ⟨b, fun t => ?_⟩
  let z : Ω := ⟨parameterPoint T t, Set.mem_univ _⟩
  have htest := (compactParametricIntegral_spec μ u hloc hsupp z LinearMap.id).2
  change compactParametricIntegral μ u hloc hsupp z = ∫ x, u x z ∂μ at htest
  have he : (fun x => u x z) =
      S.indicator (fun x => κ x * ℓ (inducedEval (extendParameter v t) (g x))) := by
    funext x
    by_cases hx : x ∈ S
    · simp only [u, Set.indicator_of_mem hx, z, flatChartValue_parameterPoint]
    · simp only [u, Set.indicator_of_notMem hx, Pi.zero_apply]
  rw [he, integral_indicator hSo.measurableSet] at htest
  exact htest.symm.trans (hb z)

/-- A countable collection of entire functions that attains the value of
an entire function at every point contains that function. -/
theorem exists_eq_of_analytic_countable_cover
    (L : ℂ → ℂ) (f : ℕ → ℂ → ℂ)
    (hL : ∀ z, AnalyticAt ℂ L z) (hf : ∀ k z, AnalyticAt ℂ (f k) z)
    (hcover : ∀ z, ∃ k, f k z = L z) : ∃ k, f k = L := by
  by_contra! h
  have hcount (k : ℕ) : {z | f k z - L z = 0}.Countable := by
    by_contra hn
    apply h k
    funext z
    apply sub_eq_zero.mp
    exact RankinSelberg.TwoBlockDeformation.eq_zero_of_not_countable
      (fun w => ((hf k w).sub (hL w)).differentiableAt) hn z
  have hincl : (Set.univ : Set ℂ) ⊆ ⋃ k, {z | f k z - L z = 0} := by
    intro z _
    obtain ⟨k, hk⟩ := hcover z
    exact Set.mem_iUnion.mpr ⟨k, sub_eq_zero.mpr hk⟩
  have huniv := (Set.countable_iUnion hcount).mono hincl
  exact Cardinal.not_countable_real (by simpa using huniv.preimage Complex.ofReal_injective)

end Langlands.NormalizedIntertwining

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory NormalizedIntertwining
open scoped Pointwise

universe uF uV

private theorem compact_subset_monotone_open {U : Type*} [TopologicalSpace U] {C : Set U}
    (hC : IsCompact C) (S : ℕ → Set U) (hS : ∀ k, IsOpen (S k))
    (hmono : Monotone S) (hcover : ∀ u : U, ∃ k, u ∈ S k) : ∃ k, C ⊆ S k := by
  have hsub : C ⊆ ⋃ k, S k := fun u _ => Set.mem_iUnion.mpr (hcover u)
  obtain ⟨d, hd⟩ := hC.elim_finite_subcover S hS hsub
  refine ⟨d.sup id, fun u hu => ?_⟩
  obtain ⟨k, hk, hku⟩ := Set.mem_iUnion₂.mp (hd hu)
  exact hmono (Finset.le_sup (f := id) hk) hku

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

private local instance fieldTopology : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
private local instance fieldT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2

variable (r c : ℕ)
local notation "D" => upperUnipotent r F.Carrier × upperUnipotent c F.Carrier
local notation "X" => Matrix (Fin r) (Fin c) F.Carrier

/-- A countable sequence of compact open radical subgroups meets every pair
of compact open Levi and additive thresholds. -/
theorem exists_cofinalLeviTruncations :
    ∃ L : ℕ → OpenAddSubgroup X, (∀ k, IsCompact (L k : Set X)) ∧
      ∀ (Γ : OpenSubgroup D) (K : OpenAddSubgroup X),
        IsCompact (Γ : Set D) → IsCompact (K : Set X) →
        ∃ k, K ≤ L k ∧ ∀ u ∈ Γ, u • (L k : Set X) ⊆ (L k : Set X) := by
  obtain ⟨G₁, hG₁, hmono₁, hcover₁⟩ :=
    RankinSelberg.TwoBlockDeformation.exists_upperUnipotent_exhaustion F r
  obtain ⟨G₂, hG₂, hmono₂, hcover₂⟩ :=
    RankinSelberg.TwoBlockDeformation.exists_upperUnipotent_exhaustion F c
  let G (i : ℕ) := (G₁ i).prod (G₂ i)
  have hG (i : ℕ) : IsCompact (G i : Set D) := (hG₁ i).prod (hG₂ i)
  have hmG : Monotone (fun k => (G k : Set D)) :=
    fun _ _ h _ hu => ⟨hmono₁ h hu.1, hmono₂ h hu.2⟩
  have hcG (u : D) : ∃ k, u ∈ G k := by
    obtain ⟨i, hi⟩ := hcover₁ u.1
    obtain ⟨j, hj⟩ := hcover₂ u.2
    exact ⟨max i j, hmono₁ (le_max_left _ _) hi, hmono₂ (le_max_right _ _) hj⟩
  obtain ⟨E, hE, hEcofinal⟩ := RankinSelberg.TwoBlockDeformation.exists_matrix_exhaustion F r c
  choose L hL hLE hLG using fun i j =>
    exists_compactOpen_radical_contains F (G i) (hG i) (E j) (hE j)
  refine ⟨fun k => L (Nat.unpair k).1 (Nat.unpair k).2, fun _ => hL _ _, ?_⟩
  intro Γ K hΓ hK
  obtain ⟨i, hi⟩ := compact_subset_monotone_open hΓ (fun k => (G k : Set D))
    (fun k => (G k).isOpen) hmG hcG
  obtain ⟨j, hj⟩ := hEcofinal (K : Set X) hK
  refine ⟨Nat.pair i j, ?_⟩
  simp only [Nat.unpair_pair]
  exact ⟨hj.trans (hLE i j), fun u hu => hLG i j u (hi hu)⟩

set_option maxHeartbeats 850000 in
/-- On an analytic parameter line, an entire stabilized integral of a flat
section is given by the regular scalar of one compact truncation. -/
theorem exists_truncatedFlatCoefficient_regular_of_stabilizes
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (v : induced F.canonicalTopologicalData B π 0) (g : X → GeneralLinear N F.Carrier)
    (hg : Continuous g) (κ : X → ℂ) (hκ : IsLocallyConstant κ)
    (ℓ : BlockTensor F.canonicalTopologicalData B π →ₗ[ℂ] ℂ)
    (θ : ℂ → Fin B.length → ℂ) (hθ : ∀ s, AnalyticAt ℂ θ s)
    (J : ℂ → ℂ) (hJ : ∀ s, AnalyticAt ℂ J s)
    (hstable : ∀ s, HasActionStableIntegral D μ
      (fun x => κ x * ℓ (inducedEval (extendParameter v (θ s)) (g x))) (J s)) :
    ∃ b : RegularFunction F.canonicalTopologicalData (Fin B.length), ∀ s : ℂ,
      regularEval F.canonicalTopologicalData b (θ s) = J s := by
  obtain ⟨L, hL, hcofinal⟩ := exists_cofinalLeviTruncations F r c
  choose b hb using fun k =>
    exists_truncatedFlatCoefficient_regular π μ (L k : Set X) (hL k) (L k).isOpen v g hg κ hκ ℓ
  let j (k : ℕ) (s : ℂ) := regularEval F.canonicalTopologicalData (b k) (θ s)
  have haj (k : ℕ) (s : ℂ) : AnalyticAt ℂ (j k) s :=
    ((analyticOnNhd_regularEval F.canonicalTopologicalData (b k)) (θ s) (Set.mem_univ _)).comp (hθ s)
  have hcover (s : ℂ) : ∃ k, j k s = J s := by
    obtain ⟨Γ, hΓ, K, hK, h⟩ := hstable s
    obtain ⟨k, hk, hΓk⟩ := hcofinal Γ K hΓ hK
    exact ⟨k, (hb k (θ s)).symm.trans (h (L k) (hL k) hk hΓk).2⟩
  obtain ⟨k, hk⟩ := exists_eq_of_analytic_countable_cover J j hJ haj hcover
  exact ⟨b k, fun s => congrFun hk s⟩

end Langlands.Shahidi
