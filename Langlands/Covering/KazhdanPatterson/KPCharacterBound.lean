import Langlands.Covering.KazhdanPatterson.KPWeightedCoefficient
import Langlands.Covering.KazhdanPatterson.WindowCharacterPairing
import Langlands.Covering.KazhdanPatterson.KPStarCharacterDeterminationReductionProof
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform

/-! # A discriminant bound and absolute convergence of the character pairing -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl)
open _root_.Topology

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection G))

local notation "E" => G.Extension
local notation "Q" => E ⧸ Subgroup.center E

/-- A uniform discriminant bound on the regular semisimple part of a set. -/
def HasKPCharacterBoundOn (Θ : E → ℂ) (S : Set E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, IsRegularSemisimple (projection G x) →
    kpWeylDiscriminantFactor (projection G x) * ‖Θ x‖ ≤ C

theorem hasKPCharacterBoundOn_of_isCompact [TopologicalSpace E] {Θ : E → ℂ}
    (hΘ : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ C : ℝ, ∀ y ∈ U, IsRegularSemisimple (projection G y) →
      kpWeylDiscriminantFactor (projection G y) * ‖Θ y‖ ≤ C)
    {K : Set E} (hK : IsCompact K) : HasKPCharacterBoundOn G Θ K := by
  classical
  choose U hU C hC using hΘ
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover U (fun x _ => hU x)
  refine ⟨∑ x ∈ s, max (C x) 0, Finset.sum_nonneg fun x _ => le_max_right _ _, ?_⟩
  intro y hy hreg
  obtain ⟨x, hx, hyU⟩ := Set.mem_iUnion₂.mp (hs.2 hy)
  exact ((hC x y hyU hreg).trans (le_max_left _ _)).trans
    (Finset.single_le_sum (fun x _ => le_max_right _ _) hx)

/-- Local integrability and a discriminant bound on the window give absolute convergence
of the full pairing with a genuine square-integrable coefficient. -/
theorem integrable_windowCharacterPairing [CharZero F] (hr : 0 < r) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ E V)
    (hgen : ∀ a u, π (inl G a) u = (ε.val a : ℂ) • u) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure], IsSquareIntegrableModCenter π μ →
    ∀ (ν : Measure E) [ν.IsHaarMeasure] (Θ : E → ℂ), LocallyIntegrable Θ ν →
      HasKPCharacterBoundOn G Θ (kpDeterminantWindow G) →
    ∀ (d : ℝ) (v : V) (ℓ : SmoothDual π),
      Integrable (windowCharacterPairing Θ π (kpDeterminantWindow G) d v ℓ) ν := by
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  intro μ _ hπ ν _ Θ hΘ hb d v ℓ
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have := localSplit_secondCountableTopology G D
  have hS := (isClopen_kpDeterminantWindow G D).isOpen.measurableSet
  have he : windowCharacterPairing Θ π (kpDeterminantWindow G) d v ℓ =
      (kpDeterminantWindow G).indicator (fun x => Θ x * ellipticTestCoefficient π d v ℓ x) := by
    ext x
    by_cases hx : x ∈ kpDeterminantWindow G <;> simp [windowCharacterPairing, hx]
  rw [he, integrable_indicator_iff hS]
  obtain ⟨C, -, hC⟩ := hb
  have hi := integrableOn_kpWeightedCoefficient G D π hr hn ε hgen μ hπ ν v ℓ
  have hm := hΘ.aestronglyMeasurable.mul
    (continuous_ellipticTestCoefficient π d v ℓ hπ.1).aestronglyMeasurable
  refine (hi.integrable.const_mul (C * ‖(d : ℂ)‖)).mono' hm.restrict ?_
  filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae
    (ae_regularSemisimple_projection G D hn ν)] with x hx hreg
  have hpos := kpWeylDiscriminantFactor_pos hreg
  have hle : ‖Θ x‖ ≤ C * (kpWeylDiscriminantFactor (projection G x))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hC x hx hreg
  simp only [ellipticTestCoefficient, norm_mul, norm_star, kpWeightedCoefficient]
  exact (mul_le_mul_of_nonneg_right hle (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
    (by ring)

end Langlands.KazhdanPatterson
