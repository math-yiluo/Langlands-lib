import Langlands.Covering.KazhdanPatterson.KPRegularRootBound
import Langlands.Covering.KazhdanPatterson.KPRegularStarDual
import Langlands.Covering.KazhdanPatterson.KPRegularTraceBound
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform
import Langlands.JacquetLanglands.LocalValueDensity

/-! # Locally integrable regular transfer of a square-integrable character -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis JacquetLanglands Set Filter
open NormalizedTwoCocycle.Extension (projection inl)
open Hecke.TestFunction (characteristic characteristic_apply)

attribute [local instance] trivialCoefficientAction

/-- Local values with a uniform discriminant estimate give a locally integrable
function on the cover, with arbitrary values allowed on the singular set. -/
theorem kpLocallyIntegrable_of_regular_bound
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} (hn : (n : F) ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) :
    letI := D.topology
    letI : MeasurableSpace σ.Extension := borel _
    ∀ (ν : Measure σ.Extension) [ν.IsHaarMeasure] (T : Distribution σ.Extension)
      (θ : σ.Extension → ℂ) (B : ℝ),
    (∀ g, IsRegularSemisimple (projection σ g) → HasLocalValue ν T g (θ g) ∧
      ‖θ g‖ * kpWeylDiscriminantFactor (projection σ g) ≤ B) → LocallyIntegrable θ ν := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  intro ν _ T θ B h
  let U := {g | IsRegularSemisimple (projection σ g)}
  have ho : IsOpen U := (BaseChange.isOpen_regularSemisimple (F := F) r).preimage D.continuous_projection
  have he : ∀ᵐ g ∂ν, g ∈ U := ae_regularSemisimple_projection σ D hn ν
  have hc : ContinuousOn θ U := by
    intro g hg
    obtain ⟨V,hV,hgV,hval⟩ := (h g hg).1
    apply continuousWithinAt_const.congr_of_eventuallyEq _ rfl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hgV)] with y hy hyV
    exact (h y hy).1.unique ⟨V,hV,hyV,hval⟩
  have hm := hc.aestronglyMeasurable (μ := ν) ho.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem he] at hm
  intro g
  obtain ⟨J,hJ,hJo,hgJ,-⟩ := exists_isCompact_isClopen_subset isOpen_univ (mem_univ g)
  refine ⟨J,hJo.isOpen.mem_nhds hgJ,?_⟩
  have hi := kpDiscriminantTestMass_integrable σ D hn ν (characteristic hJo hJ)
  refine (hi.mul_const B).integrableOn.mono' hm.restrict ?_
  filter_upwards [ae_restrict_mem hJo.isOpen.measurableSet, ae_restrict_of_ae he] with y hy hyU
  rw [characteristic_apply, indicator_of_mem hy, norm_one, one_mul]
  exact (le_inv_mul_iff₀ (kpWeylDiscriminantFactor_pos hyU)).mpr ((mul_comm _ _).trans_le (h y hyU).2)

/-- The dual of regular star pullback for an ordinary discrete series has a
locally integrable density on regular tests and a global Weyl factor bound. -/
def KPRegularStarDensityStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)] (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    let τ := κ.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection τ),
    letI := D.topology
    letI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    letI : MeasurableSpace τ.Extension := borel _
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    haveI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (ν : Measure τ.Extension) [ν.IsHaarMeasure],
    (∀ g : τ.Extension, ∃ U : Set τ.Extension, IsOpen U ∧ g ∈ U ∧
      InjOn (projection τ) U ∧ ∀ J ⊆ U, μ (projection τ '' J) = ν J) →
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear r F) V)
      (hπ : IsSquareIntegrable π), π.IsIrreducible → ∀ C : ℂ,
    let A := C • kpRegularStarDual hn κ H c ε (Character.distribution μ π hπ.isAdmissible)
    ∃ (B : ℝ) (θ : τ.Extension → ℂ), 0 ≤ B ∧ LocallyIntegrable θ ν ∧
      (∀ g, IsRegularSemisimple (projection τ g) → HasLocalValue ν A g (θ g) ∧
        ‖θ g‖ * kpWeylDiscriminantFactor (projection τ g) ≤ B) ∧
      ∀ f : SchwartzBruhat τ.Extension, (∀ g, f g ≠ 0 → IsRegularSemisimple (projection τ g)) →
        A f = ∫ g, f g * θ g ∂ν

set_option maxHeartbeats 1500000 in
theorem kpRegularStarDensity : KPRegularStarDensityStatement := by
  classical
  intro F _ _ _ _ _ r n _ _ hn κ H c ε τ D
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace τ.Extension := borel _
  have : BorelSpace τ.Extension := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  intro μ _ _ ν _ hvol V _ _ π hπ hi C A
  let T := Character.distribution μ π hπ.isAdmissible
  obtain ⟨B,hB,hbnd⟩ := kpRegularRootBound F r n (NeZero.pos n) π hπ hi
  let d := LocalField.residueNormalizedAbsoluteValue F (n : F)
  have hd : 0 < d := AbsoluteValue.pos _ hn
  let M := ‖C‖ / d ^ r * B
  have hM : 0 ≤ M := by unfold M; positivity
  have h (g : τ.Extension) (hg : IsRegularSemisimple (projection τ g)) :
      ∃ a : ℂ, HasLocalValue ν A g a ∧ ‖a‖ * kpWeylDiscriminantFactor (projection τ g) ≤ M := by
    by_cases hp : ∃ x : GeneralLinear r F, projection τ g = x ^ n
    case neg =>
      refine ⟨0, kpRegularStarDual_nonpower hn κ H c ε D μ ν T C g hg (fun x hx => hp ⟨x,hx.symm⟩), ?_⟩
      simpa using hM
    obtain ⟨x,hx⟩ := hp
    have hr : IsRegularSemisimple (x ^ n) := hx ▸ hg
    have hb (t : GeneralLinear r F) (ht : t ^ n = x ^ n) : ∃ b, HasCharacterValue π hπ.isAdmissible t b :=
      BaseChange.ordinaryRegularSemisimpleCharacterValues_charZero F r π hπ.isAdmissible hi t
        (kpRegular_of_regular_pow (show IsRegularSemisimple (t ^ n) by rw [ht]; exact hr))
    choose! b hb using hb
    have hv := kpRegularStarLocalValue hn κ H c ε D μ ν T A C b x hr
      (fun t ht => hb t ht μ) (hvol _) (by
        intro k hk
        let l : SchwartzBruhat (GeneralLinear r F) := ⟨_, kpStarPullback_mem hn κ H c D ε k
          (fun y hy => (hk y hy).2) (kpRegularStarContinuity hn κ H c D)⟩
        refine ⟨l, fun _ => rfl, ?_⟩
        unfold A
        rw [LinearMap.smul_apply, kpRegularStarDual_apply hn κ H c ε T k l (fun _ => rfl), smul_eq_mul])
    have hk : g * (kpTwistedStarMap hn κ H c x)⁻¹ ∈ (projection τ).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, projection_kpTwistedStarMap, hx, mul_inv_cancel]
    rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
    obtain ⟨a, ha⟩ := hk
    have hs : inl τ a * kpTwistedStarMap hn κ H c x = g := by rw [ha, inv_mul_cancel_right]
    rw [hx, ← hs]
    refine ⟨_, kpLocalValue_mul_left (a := (ε.val a : ℂ)) hv ?_, ?_⟩
    · intro k
      unfold A
      rw [LinearMap.smul_apply, LinearMap.smul_apply, kpRegularStarDual_translate,
        smul_eq_mul, smul_eq_mul, mul_left_comm]
    have hΔ := kpWeylDiscriminantFactor_pos hr
    rw [norm_mul, Analysis.norm_finiteCharacter ε.val a, one_mul, norm_mul, norm_div, norm_mul,
      norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hΔ.le, Real.norm_of_nonneg hd.le]
    have hz := hbnd _ hr b (fun t => (ε.val (kpTwistedStarLiftRatio hn κ H c x t) : ℂ)) hb
      (fun t _ => Analysis.norm_finiteCharacter ε.val _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hz (show 0 ≤ ‖C‖ / d ^ r by positivity))
    change ‖C‖ / (kpWeylDiscriminantFactor (x ^ n) * d ^ r) * _ * _ = _
    field_simp
  choose! θ hθ using h
  refine ⟨M, θ, hM, kpLocallyIntegrable_of_regular_bound hn τ D ν A θ M hθ, hθ, ?_⟩
  intro f hf
  exact (HasLocalValue.integrable_mul_and_eq_integral (U := {g | IsRegularSemisimple (projection τ g)})
    (θ := θ) (fun g hg => (hθ g hg).1) f (fun g hg => hf g hg)).2

#check KPRegularStarDensityStatement
end Langlands.KazhdanPatterson
