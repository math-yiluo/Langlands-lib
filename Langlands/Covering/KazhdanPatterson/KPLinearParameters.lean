import Langlands.Covering.KazhdanPatterson.KPLinearCoefficient
import Langlands.Covering.KazhdanPatterson.KPCuspidalSatakeParameters

/-! # Outside parameters for all cuspidal terms at a given level -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Classical MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
  heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  (r : ℕ) (V : Finset (Global.FinitePlace K))

local notation "C" => PositiveRankCuspidalClass K
local notation "W" => {v // v ∉ V}
local notation "P" => (W → Eigenvalues (r + 1))

/-- A rank `r + 1` split-centre-trivial realization of the class with a spectral
system defined everywhere outside `V`. -/
def KPLinearSupport (A : C) : Prop :=
  ∃ S : CuspidalOperatorRealization K r, PositiveRankCuspidalClass.ofFixedRank S.isoClass = A ∧
    CuspidalPairPoles.IsTrivialOnSplitCentre S ∧
    ∃ s : SpectralSystem (Global.FinitePlace K) (r + 1), s.exceptional ⊆ V ∧
      CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.isoClass s

/-- Use any attached unramified system on the support. The all-ones tuple elsewhere
merely makes the parameter map total. -/
def kpLinearParameters (A : C) : P :=
  if h : KPLinearSupport r V A then
    let hs := h.choose_spec.2.2
    fun w => hs.choose.eigenvalues w.val (fun hw => w.property (hs.choose_spec.1 hw))
  else fun _ => Eigenvalues.ofTuple (fun _ => 1)

variable {r V}

theorem kpLinearParameters_apply (S : CuspidalOperatorRealization K r)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (s : SpectralSystem (Global.FinitePlace K) (r + 1)) (hV : s.exceptional ⊆ V)
    (hs : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.isoClass s) :
    kpLinearParameters r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) =
      fun w => s.eigenvalues w.val (fun hw => w.property (hV hw)) := by
  unfold kpLinearParameters
  split
  · rename_i h
    have he := PositiveRankCuspidalClass.ofFixedRank_injective r h.choose_spec.1
    have ha := h.choose_spec.2.2.choose_spec.2
    rw [← he] at hs
    funext w
    exact ha.eigenvalues_eq hs w.val _ _
  · rename_i h
    exact (h ⟨S, rfl, hS, s, hV, hs⟩).elim

variable {n : ℕ} {e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}

local notation "I" => KPSphericalCuspidalFamily n r e V

theorem kpLinearParameters_prescribed (i : I) :
    kpLinearParameters r V (PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass) =
      i.parameters :=
  kpLinearParameters_apply i.val.1 i.property.2.2.1 i.val.2 i.property.1 i.property.2.1

/-- The non-prescribed part alone must be supported. The prescribed coefficient
already has the required support, independently of its norm and trace inputs. -/
theorem kpLinearCoefficient_support (d : I → ℝ) (t : ℝ)
    (z : ∀ _ : V, CuspidalOperatorRealization.IsoClass K r → ℂ) (a : I → ℂ) (a₀ : C → ℂ)
    (h₀ : ∀ A, (∀ i : I, PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass ≠ A) →
      a₀ A ≠ 0 → KPLinearSupport r V A) (A : C) (hA : kpLinearCoefficient d t z a a₀ A ≠ 0) :
    KPLinearSupport r V A := by
  by_cases h : ∃ i : I, PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass = A
  · obtain ⟨i, rfl⟩ := h
    exact ⟨i.val.1, rfl, i.property.2.2.1, i.val.2, i.property.1, i.property.2.1⟩
  · rw [kpLinearCoefficient_of_outside d t z a a₀ (not_exists.mp h)] at hA
    exact h₀ A (not_exists.mp h) hA

theorem KPLinearSupport.unitary {A : C} (h : KPLinearSupport r V A) (w : W) :
    KPUnitarySatakeParameter (padicField w.val) (kpLinearParameters r V A w) := by
  obtain ⟨S, rfl, hS, s, hV, hs⟩ := h
  rw [kpLinearParameters_apply S hS s hV hs]
  exact kpUnitarySatakeParameter_of_splitCentre S hS s hs w.val (fun hw => w.property (hV hw))

theorem KPLinearSupport.isobaric {A : C} (h : KPLinearSupport r V A) :
    KPHasIsobaricParameters (V := V) (IsobaricData.ofCuspidal A) (kpLinearParameters r V A) := by
  obtain ⟨S, rfl, hS, s, hV, hs⟩ := h
  rw [kpLinearParameters_apply S hS s hV hs]
  let B := PositiveRankCuspidalClass.ofFixedRank S.isoClass
  have hB : PositiveRankCuspidalClass.HasSpectralSystem.{0, 0} B s := hs
  obtain ⟨t, ht⟩ : ∃ t : SpectralSystem (Global.FinitePlace K) (IsobaricData.ofCuspidal B).rank,
      s.SameEulerPolynomials t := by
    rw [IsobaricData.rank_ofCuspidal]
    exact ⟨s, SpectralSystem.sameEulerPolynomials_refl _⟩
  refine ⟨t, IsobaricData.hasSpectralSystem_ofCuspidal_of hB ht, ?_⟩
  filter_upwards [ht] with v hv hW ht'
  exact hv (fun hw => hW (hV hw)) ht'

end Langlands.KazhdanPatterson
