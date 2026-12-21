import Langlands.Covering.KazhdanPatterson.KPLeviLocalCorrection
import Langlands.Covering.KazhdanPatterson.KPLeviLocalModelBounds
import Langlands.Covering.KazhdanPatterson.KPDiscreteSphericalComponentProof
import Langlands.Covering.KazhdanPatterson.KPDiscreteSphericalLineProof

/-! # Hecke bounds for the power subgroup of an adelic KP factor -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 60000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open scoped Classical
open Langlands.Analysis Langlands.UnitaryOccurrence _root_.Topology Filter
open Global KTheory NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open private RestrictedFactor.fixed_of_small from Langlands.Covering.KazhdanPatterson.KPRestrictedFactorProof
open private eventually_liftedLevel_mem from Langlands.Covering.KazhdanPatterson.KPDiscreteSphericalComponentProof
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {M E : Type} [Group M] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c)
local notation "A" => C.datum.cocycle.Extension

/-- An adelic factor generating with its centralizer, on which the action
is continuous and has the given genuine character. -/
def IsGenuineFactor (ρ : Representation ℂ M E) (j : A →* M) : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  IsCentralizerFactor j ∧ (∀ x, Continuous fun g => ρ (j g) x) ∧
    ∀ a x, ρ (j (inl C.datum.cocycle a)) x = (C.ε.val a : ℂ) • x

variable [CompleteSpace E] [Nontrivial E] {ρ : Representation ℂ M E} {j : C.datum.cocycle.Extension →* M}
  (hn : ∀ m x, ‖ρ m x‖ = ‖x‖) (hi : IsIrreducibleAction ρ)
  (hj : C.IsGenuineFactor ρ j) (hr : n.Coprime (r+1)) (v : Global.FinitePlace K)
local notation "b" => (Sum.inl v : KTheory.NumberFieldPlace K)
local notation "J" => C.datum.localEmbedding b
local notation "L" => C.datum.liftedLevel b
local notation "G" => (C.datum.localCocycle b).Extension
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "ε" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property

include hi hj hr in
theorem factor_place_bounds :
    letI := C.topology
    HasRestrictedCompressions ((boundedAction ρ hn).comp (j.comp J))
      (C.localFinitePower b) L (b ∈ kpNumberFieldTamePlaces (K := K) n ∧ IsOpen (L : Set G)) := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  obtain ⟨D⟩ := C.exists_twistedSplitting v
  let := D.topology
  have hJ : IsCentralizerFactor J := by
    intro x
    obtain ⟨z,hz,y,hy,_⟩ := C.datum.exists_eq_localCommutant_mul_localEmbedding b x
    exact ⟨z,fun g => (show Commute (J g) z from C.datum.mem_localCommutant.mp hz g).symm,y,hy⟩
  have hc (x : E) : Continuous fun g => ρ (j (J g)) x :=
    (hj.2.1 x).comp (C.datum.continuous_localEmbedding C.levels b)
  refine HasRestrictedCompressions.of_split σ D (kpFinitePlace_natCast_ne_zero v) hn hi
    (j.comp J) (hj.1.comp hJ) hc (C.traceLocalHomeomorph v D) (C.finitePowerOpen v)
    (C.localFinitePower_factor v hr) L (C.localFinitePower_levelCorrection v hr) _
    (fun h => ⟨h.2,isCompact_kpLiftedLevel C.datum v h.1 (C.proj b) h.2⟩) (ε).val ?_ ?_
  · intro a x
    change ρ (j (J (C.traceLocalEquiv v (inl σ a)))) x = _
    rw [← C.traceLocalEquiv_embedding v,← twistedEmbedding, C.twistedEmbedding_inl v]
    exact hj.2.2 _ x
  · intro h V _ _ τ ht ha hg
    exact kpDiscreteSphericalLine K n hζ r c C.hc C.ρ C.J C.hJ C.s C.hs C.hcoeff v h.1
      D ε V τ ht ha hg

include hj in
theorem eventually_factor_fixed :
    ∀ᶠ w : Global.FinitePlace K in cofinite, fixedSpace
      ((boundedAction ρ hn).comp (j.comp (C.datum.localEmbedding (.inl w))))
        (C.datum.liftedLevel (.inl w)) ≠ ⊥ := by
  let := C.topology
  let := C.datum.adelicTopology
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  have hp := norm_pos_iff.mpr hx
  have hU : {g : A | ‖ρ (j g) x - x‖ < ‖x‖ / 2} ∈ 𝓝 (1 : A) := by
    apply (isOpen_lt ((hj.2.1 x).sub continuous_const).norm continuous_const).mem_nhds
    change ‖ρ (j 1) x - x‖ < ‖x‖ / 2
    rw [map_one,map_one]
    change ‖x - x‖ < ‖x‖ / 2
    rw [sub_self,norm_zero]
    exact half_pos hp
  have hco : Tendsto (Sum.inl : Global.FinitePlace K → KTheory.NumberFieldPlace K) cofinite cofinite :=
    Sum.inl_injective.tendsto_cofinite
  filter_upwards [hco.eventually (eventually_liftedLevel_mem C.datum hU)] with w hw
  exact RestrictedFactor.fixed_of_small _ (fun g => inner_map_map_of_norm hn
    (j (C.datum.localEmbedding (.inl w) g))) _ x hp hw

include hi hj hr in
/-- Restrict a genuine adelic factor to its determinant-power subgroup. -/
theorem powerHecke_of_factor : C.HasPowerHeckeBounds ρ hn (j.comp C.idelePower.subtype) := by
  let := C.topology
  refine C.powerHecke_of_places hn _ (fun w => (C.factor_place_bounds hn hi hj hr w).1) ?_
  have hco : Tendsto (Sum.inl : Global.FinitePlace K → KTheory.NumberFieldPlace K) cofinite cofinite :=
    Sum.inl_injective.tendsto_cofinite
  filter_upwards [hco.eventually (eventually_kpNumberFieldTamePlaces n), hco.eventually C.levels,
    C.eventually_factor_fixed hn hj] with w ht ho hf
  exact (C.factor_place_bounds hn hi hj hr w).2 ⟨ht,ho⟩ hf

end Langlands.KazhdanPatterson.KPTraceCoverData
