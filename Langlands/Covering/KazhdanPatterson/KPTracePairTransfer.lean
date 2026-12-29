import Langlands.Covering.KazhdanPatterson.KPTracePairWeight
import Langlands.Covering.KazhdanPatterson.KPArchRegularOrbit

/-! # Descent of a real signed-square comparison to the last two coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open _root_.Topology GeneralLinear BaseChange TraceFormula QuotientIntegration JacquetLanglands
open Langlands.Archimedean (unitaryCompact)
open Langlands.Global.RankinSelbergGlobal
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator NNReal ENNReal
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance glBorel (k : ℕ) : MeasurableSpace (GeneralLinear k ℝ) := borel _
private local instance glBorelSpace (k : ℕ) : BorelSpace (GeneralLinear k ℝ) := ⟨rfl⟩
private local instance glSecondCountable (k : ℕ) : SecondCountableTopology (GeneralLinear k ℝ) :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
private local instance glLocallyCompact (k : ℕ) : LocallyCompactSpace (GeneralLinear k ℝ) :=
  Units.isOpenEmbedding_val.locallyCompactSpace

attribute [local instance] realOrbitQuotient_t2 realOrbitQuotient_countable
  realOrbitQuotient_locallyCompact

open scoped CompactlySupported
open KTheory NumberField
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup

namespace RealSpinCover
variable {r : ℕ} {E : Type} [Group E] [TopologicalSpace E] (C : RealSpinCover r E)
  (A : BlockShape r)
local notation "R" => A.unipotentRadical ℝ

private theorem exists_radicalLift : ∃ l : R → E, Continuous l ∧ l 1 = 1 ∧
    ∀ n, C.proj (l n) = n.val.val := by
  let e := A.radicalCoordinatesHomeomorph ℝ
  let f : C(R, GeneralLinear r ℝ) := ⟨fun n => n.val.val,
    continuous_subtype_val.comp continuous_subtype_val⟩
  have he : C.proj 1 = (f.comp ⟨e.symm,e.symm.continuous⟩) (e 1) := by
    change C.proj 1 = f (e.symm (e 1))
    rw [map_one, e.symm_apply_apply]
    rfl
  obtain ⟨g, ⟨hg,hπ⟩, _⟩ := C.covering.existsUnique_continuousMap_lifts _ _ _ he
  refine ⟨g ∘ e, g.continuous.comp e.continuous, hg, fun n => ?_⟩
  exact (congrFun hπ (e n)).trans (congrArg f (e.symm_apply_apply n))

/-- The continuous lift of the unipotent radical taking the identity to the identity. -/
def radicalLift : R → E := (C.exists_radicalLift A).choose

theorem continuous_radicalLift : Continuous (C.radicalLift A) :=
  (C.exists_radicalLift A).choose_spec.1

theorem radicalLift_one : C.radicalLift A 1 = 1 :=
  (C.exists_radicalLift A).choose_spec.2.1

theorem proj_radicalLift (n : R) : C.proj (C.radicalLift A n) = n.val.val :=
  (C.exists_radicalLift A).choose_spec.2.2 n

end RealSpinCover

variable {k : ℕ} [NeZero k] {y : GeneralLinear k ℝ} {v : GeneralLinear 2 ℝ}
local notation "B" => realPairShape k
local notation "G" => GeneralLinear (k+2) ℝ
local notation "Y" => GeneralLinear k ℝ
local notation "V" => GeneralLinear 2 ℝ
local notation "U" => (B).unipotentRadical ℝ
local notation "O" => Matrix.unitaryGroup (Fin (k+2)) ℝ
local notation "P[" x "]" => twistedOrbitFunction (MonoidHom.id _) x id
local notation "W[" x "]" => Real.sqrt ‖weylDiscriminant x‖
local notation "D[" c "]" => realSpinKPModel (k+2) c
local notation "E[" c "]" => (realSpinKPCocycle (k+2) c).Extension

private theorem realPair_displacement_val (t : Y) (w : V) (n : U) :
    (parabolicRadicalDisplacement B (realPairLevi k (t,w)) n).val.val =
    (realPairBlock t w)⁻¹ * n.val.val⁻¹ * realPairBlock t w * n.val.val := rfl

private theorem realPair_displacement_one (t : Y) (w : V) :
    parabolicRadicalDisplacement B (realPairLevi k (t,w)) 1 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [realPair_displacement_val]
  simp

variable {c : ℤ} {f : C_c(GeneralLinear (k+2) ℝ,ℂ)}
  {u : (realSpinKPCocycle (k+2) c).Extension → ℂ}

theorem realSignedSquare_pair (c : ℤ) (s : ℤˣ) (t : Y) (w : V) (n : U) :
    realSignedSquare c s (n.val.val⁻¹ * realPairBlock t w * n.val.val) =
      realSignedSquare c s (realPairBlock t w) * (D[c]).radicalLift B
        (parabolicRadicalDisplacement B (realPairLevi k (t ^ 2,w ^ 2)) n) := by
  let : ContractibleSpace U := ((B).radicalCoordinatesHomeomorph ℝ).contractibleSpace
  have hn : Continuous fun n : U => n.val.val := continuous_subtype_val.comp continuous_subtype_val
  have hp (x : G) : (D[c]).proj (realSignedSquare c s x) = x ^ 2 := by
    rw [realSpinKPModel_proj, projection_realSignedSquare]
  have hl : Continuous fun z : U =>
      realSignedSquare c s (z.val.val⁻¹ * realPairBlock t w * z.val.val) :=
    (continuous_realSignedSquare c s).comp ((hn.inv.mul continuous_const).mul hn)
  have hr : Continuous fun z : U => realSignedSquare c s (realPairBlock t w) *
      (D[c]).radicalLift B (parabolicRadicalDisplacement B (realPairLevi k (t ^ 2,w ^ 2)) z) :=
    continuous_const.mul (((D[c]).continuous_radicalLift B).comp
      (continuous_parabolicRadicalDisplacement B (realPairLevi k (t ^ 2,w ^ 2))))
  refine congrFun ((D[c]).covering.eq_of_comp_eq hl hr ?_ 1 ?_) n
  · funext z
    simp only [Function.comp_apply, hp, map_mul, RealSpinCover.proj_radicalLift,
      realPair_displacement_val, ← realPairBlock_pow]
    simp only [sq]
    group
  · simp only [Subgroup.coe_one, inv_one, one_mul, mul_one,
      realPair_displacement_one, RealSpinCover.radicalLift_one]

/-- Normalized descent of a linear test along the first orbit and the radical. -/
def realPairLinear (μ : RealOrbitMeasure y) (η : Measure U) (f : C_c(G,ℂ)) : V → ℂ :=
  realPairTransform μ η 1 (fun t w z => f (realPairBlock t w * z.val.val))

/-- Normalized descent of a cover test using signed squares on the Levi. -/
def realPairSquare (μ : RealOrbitMeasure y) (η : Measure U) (c : ℤ) (s : ℤˣ)
    (u : E[c] → ℂ) : V → ℂ :=
  realPairTransform μ η 2 (fun t w z =>
    u (realSignedSquare c s (realPairBlock t w) * (D[c]).radicalLift B z))

private theorem orbital_realPairLinear (hd : IsRegularSemisimple (realPairBlock y v))
    (μ : RealOrbitMeasure y) (ν : RealOrbitMeasure v) (η : Measure U) [η.IsHaarMeasure]
    (f : C_c(G,ℂ)) :
    W[realPairBlock y v] • orbitalIntegral v ν.μ (realPairAverage μ η f) =
      W[v] • orbitalIntegral v ν.μ (realPairLinear μ η f) := by
  have hh : RealPairDisplacement k 1 f (fun t w z => f (realPairBlock t w * z.val.val)) := by
    refine ⟨fun t w => f.continuous.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_subtype_val)), ?_⟩
    intro t w n
    simp only [pow_one, realPair_displacement_val]
    congr 1
    group
  simpa only [pow_one, realPairLinear] using hh.orbital (y := y) (v := v)
    (by rwa [pow_one]) μ ν η

private theorem orbital_realPairSquare (hd : IsRegularSemisimple (realPairBlock y v ^ 2))
    (μ : RealOrbitMeasure y) (ν : RealOrbitMeasure v) (η : Measure U) [η.IsHaarMeasure]
    (s : ℤˣ) (hu : Continuous u) :
    W[realPairBlock y v ^ 2] • orbitalIntegral v ν.μ
      (realPairAverage μ η (u ∘ realSignedSquare c s)) =
    W[v ^ 2] • orbitalIntegral v ν.μ (realPairSquare μ η c s u) := by
  have hh : RealPairDisplacement k 2 (u ∘ realSignedSquare c s)
      (fun t w z => u (realSignedSquare c s (realPairBlock t w) * (D[c]).radicalLift B z)) := by
    refine ⟨fun t w => hu.comp (continuous_const.mul ((D[c]).continuous_radicalLift B)), ?_⟩
    intro t w n
    rw [Function.comp_apply, realSignedSquare_pair]
  exact hh.orbital hd μ ν η

theorem RealSpinCover.IsAbelPair.matchAt_pair_iff (h : (D[c]).IsAbelPair f u)
    (hd : IsRegularSemisimple (realPairBlock y v))
    (hd' : IsRegularSemisimple (realPairBlock y v ^ 2))
    (μ : RealOrbitMeasure y) (ν : RealOrbitMeasure v) (η : Measure U) [η.IsHaarMeasure]
    (s : ℤˣ) :
    RealSpinMatchAt c f u (realPairBlock y v) s ↔
    W[v] • orbitalIntegral v ν.μ (realPairLinear μ η f) =
      W[v ^ 2] • orbitalIntegral v ν.μ (realPairSquare μ η c s u) := by
  let d := realPairBlock y v
  have hc : HasCompactSupport (f ∘ P[d]) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((KPArchRadial.proper_orbit_pair d hd').1.isCompact_preimage f.hasCompactSupport.isCompact)
    exact fun q hq => subset_tsupport (⇑f) hq
  have hs : HasCompactSupport ((u ∘ realSignedSquare c s) ∘ P[d]) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((KPArchRadial.proper_orbit_pair d hd').2.isCompact_preimage
        (h.2.2.2.1.isCompact.image (D[c]).continuous_proj))
    intro q hq
    exact ⟨realSignedSquare c s (P[d] q), subset_tsupport u hq, by
      rw [realSpinKPModel_proj, projection_realSignedSquare]⟩
  have hν (ρ : RealOrbitMeasure d) :
      (W[d] • orbitalIntegral d ρ.μ f =
        W[d ^ 2] • orbitalIntegral d ρ.μ (u ∘ realSignedSquare c s)) ↔
      W[v] • orbitalIntegral v ν.μ (realPairLinear μ η f) =
        W[v ^ 2] • orbitalIntegral v ν.μ (realPairSquare μ η c s u) := by
    obtain ⟨b,hb,hO⟩ := integral_realPairAverage hd ρ μ ν η
    unfold d
    rw [hO f f.continuous h.orthogonal_conj hc,
      hO _ (h.2.2.1.comp (continuous_realSignedSquare _ _)) (h.signed_orthogonal_conj _) hs,
      smul_comm _ b, smul_comm (Real.sqrt _) b, smul_right_inj hb.ne',
      orbital_realPairLinear hd μ ν η f, orbital_realPairSquare hd' μ ν η s h.2.2.1]
  constructor
  · intro hm
    obtain ⟨ρ⟩ := RealOrbitMeasure.nonempty hd
    apply (hν ρ).mp
    simpa only [Complex.real_smul] using hm ρ.μ ρ.regular ρ.invariant
  intro hm ρ hρ hi
  by_cases hn : ρ = 0
  · subst ρ
    simp [orbitalIntegral, twistedOrbitalIntegral]
  rw [← Complex.real_smul, ← Complex.real_smul]
  exact (hν ⟨ρ,hρ,hn,hi⟩).mpr hm

end Langlands.KazhdanPatterson
