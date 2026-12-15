import Langlands.Covering.KazhdanPatterson.KPStarDensityCovariance
import Langlands.Covering.KazhdanPatterson.KPRegularStarDensity
import Langlands.Covering.KazhdanPatterson.KPLocalSheetMeasure
import Langlands.Covering.KazhdanPatterson.KPMatchedLiftTrace

/-! # An invariant density with a pointwise root formula for matched traces -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis JacquetLanglands BaseChange Filter
open NormalizedTwoCocycle.Extension (projection projection_inl inl projection_surjective)
attribute [local instance] trivialCoefficientAction

def KPInvariantTraceDensityStatement : Prop :=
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
    ∀ (ν : Measure τ.Extension) [ν.IsHaarMeasure],
    let μ := ν.map (projection τ)
    ∃ hμ : μ.IsHaarMeasure, letI := hμ
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear r F) V) (hπ : IsSquareIntegrable π), π.IsIrreducible →
      ∃ (B : ℝ) (θ : τ.Extension → ℂ), 0 ≤ B ∧ LocallyIntegrable θ ν ∧
        (∀ g, IsRegularSemisimple (projection τ g) → ‖θ g‖ * kpWeylDiscriminantFactor (projection τ g) ≤ B) ∧
        Measurable θ ∧ (∀ u g, θ (u * g * u⁻¹) = θ g) ∧
        (∀ g, ¬ IsRegularSemisimple (projection τ g) → θ g = 0) ∧
        ∃ b : GeneralLinear r F → ℂ,
        (∀ t, IsRegularSemisimple t → HasCharacterValue π hπ.isAdmissible t (b t)) ∧
        (∀ g, IsRegularSemisimple (projection τ g) →
          ∃ w : GeneralLinear r F → ℂ, (∀ t, ‖w t‖ = 1) ∧
          (kpWeylDiscriminantFactor (projection τ g) : ℂ) * θ g =
            ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = projection τ g),
              (kpWeylDiscriminantFactor t : ℂ) * b t * w t) ∧
        ∀ (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat τ.Extension),
          PowerTransfer.AveragedMatch hn κ H c ε f ft →
          (∫ g, ft g * θ g ∂ν) = (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
            Character.distribution μ π hπ.isAdmissible f

set_option maxHeartbeats 3600000 in
theorem kpInvariantTraceDensity : KPInvariantTraceDensityStatement := by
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
  intro ν _ η
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have : Finite (projection τ).ker := finite_ker_projection τ hn
  have : SecondCountableTopology τ.Extension := D.secondCountableTopology (projection_surjective τ)
  have : PolishSpace τ.Extension := QuotientIntegration.polishSpace_of_locallyCompact_group _
  have hp : Continuous (projection τ) := D.continuous_projection
  have hη : η.IsHaarMeasure := Measure.isHaarMeasure_map ν (projection τ) hp (projection_surjective τ)
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection τ D hn)).2
  refine ⟨hη, ?_⟩
  intro V _ _ π hπ hi
  obtain ⟨μ,hμ,hvol⟩ := kpLocalSheetMeasure D ν
  have := generalLinear_isMulRightInvariant F r μ
  let C := (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r
  let T := Character.distribution μ π hπ.isAdmissible
  let A := C • kpRegularStarDual hn κ H c ε T
  obtain ⟨B,ψ,hB,_,hψ,-⟩ := kpRegularStarDensity hn κ H c ε D μ ν hvol π hπ hi C
  let U := {g | IsRegularSemisimple (projection τ g)}
  have ho : IsOpen U := (BaseChange.isOpen_regularSemisimple (F := F) r).preimage hp
  have hcont : ContinuousOn ψ U := by
    intro g hg
    obtain ⟨W,hW,hgW,hval⟩ := (hψ g hg).1
    apply continuousWithinAt_const.congr_of_eventuallyEq _ rfl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hgW)] with y hy hyW
    exact (hψ y hy).1.unique ⟨W,hW,hyW,hval⟩
  let θ := U.piecewise ψ (fun _ => (0 : ℂ))
  have hm : Measurable θ := hcont.measurable_piecewise continuous_zero.continuousOn ho.measurableSet
  have hθ (g) (hg : IsRegularSemisimple (projection τ g)) : HasLocalValue ν A g (θ g) ∧
      ‖θ g‖ * kpWeylDiscriminantFactor (projection τ g) ≤ B := by
    rw [show θ g = ψ g from Set.piecewise_eq_of_mem U ψ _ (show g ∈ U from hg)]
    exact hψ g hg
  have hoff (g) (hg : ¬ IsRegularSemisimple (projection τ g)) : θ g = 0 :=
    Set.piecewise_eq_of_notMem U ψ _ (show g ∉ U from hg)
  have hl := kpLocallyIntegrable_of_regular_bound hn τ D ν A θ B hθ
  obtain ⟨b, hb, loc⟩ := characterLocalIntegrability F r π hπ.isAdmissible hi
  have val (x) (hx : IsRegularSemisimple x) : HasCharacterValue π hπ.isAdmissible x (b x) :=
    hb.hasCharacterValue (loc x hx)
  have hc (x) (hx : IsRegularSemisimple x) (u) : b (u⁻¹ * x * u) = b x :=
    (val _ (isRegularSemisimple_conj hx u)).unique ((val _ hx).conjugate u)
  have h0 (g) (hg : IsRegularSemisimple (projection τ g)) (hs : ¬ ∃ x, x ^ n = projection τ g) :
      θ g = 0 := (hθ g hg).1.unique
    (kpRegularStarDual_nonpower hn κ H c ε D μ ν T C g hg (fun x hx => hs ⟨x,hx⟩))
  have ha (g) (hg : IsRegularSemisimple (projection τ g)) (a) :
      θ (inl τ a * g) = (ε.val a : ℂ) * θ g := by
    have hg' : IsRegularSemisimple (projection τ (inl τ a * g)) := by
      rw [map_mul, projection_inl, one_mul]; exact hg
    apply (hθ _ hg').1.unique
    apply kpLocalValue_mul_left (hθ g hg).1
    intro k
    rw [LinearMap.smul_apply, LinearMap.smul_apply, kpRegularStarDual_translate,
      smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hs (x : GeneralLinear r F) (hr : IsRegularSemisimple (x ^ n)) :
      (kpWeylDiscriminantFactor (x ^ n) : ℂ) * θ (kpTwistedStarMap hn κ H c x) =
      ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
        (kpWeylDiscriminantFactor t : ℂ) * b t * (ε.val (kpTwistedStarLiftRatio hn κ H c x t) : ℂ) := by
    have hreg : IsRegularSemisimple (projection τ (kpTwistedStarMap hn κ H c x)) := by
      rw [projection_kpTwistedStarMap]; exact hr
    have hv := kpRegularStarLocalValue hn κ H c ε D μ ν T A C b x hr
      (fun t ht => val t (kpRegular_of_regular_pow (show IsRegularSemisimple (t ^ n) by
        rw [ht]; exact hr)) μ) (hvol _) (by
        intro k hk
        let l : SchwartzBruhat (GeneralLinear r F) := ⟨_, kpStarPullback_mem hn κ H c D ε k
          (fun y hy => (hk y hy).2) (kpRegularStarContinuity hn κ H c D)⟩
        refine ⟨l, fun _ => rfl, ?_⟩
        unfold A
        rw [LinearMap.smul_apply, kpRegularStarDual_apply hn κ H c ε T k l (fun _ => rfl), smul_eq_mul])
    rw [(hθ _ hreg).1.unique hv]
    have hn0 : (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne'
    have hd := (kpWeylFactor_regular hr).1
    unfold C
    field_simp
  have hcov := kpStarDensityCovariance hn κ H c ε b θ hc ha h0 hs
  refine ⟨B,θ,hB,hl,fun g hg => (hθ g hg).2,hm,?_,hoff,b,val,?_,?_⟩
  · intro u g
    by_cases hg : IsRegularSemisimple (projection τ g)
    · simpa using hcov g hg u⁻¹ 1
    rw [hoff g hg,hoff]
    intro h
    apply hg
    have e := isRegularSemisimple_conj h (projection τ u)
    simpa [mul_assoc] using e
  · intro g hg
    by_cases h : ∃ x, x ^ n = projection τ g
    case neg =>
      refine ⟨fun _ => 1,fun _ => norm_one,?_⟩
      rw [h0 _ hg h,mul_zero]
      symm
      rw [← finsum_subtype_eq_finsum_cond]
      apply finsum_eq_zero_of_forall_eq_zero
      intro t
      exact (h ⟨t.val,t.property⟩).elim
    obtain ⟨x,hx⟩ := h
    have hr : IsRegularSemisimple (x ^ n) := hx.symm ▸ hg
    let S := kpTwistedStarMap hn κ H c x
    have hk : g * S⁻¹ ∈ (projection τ).ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,show projection τ S = x^n from
        projection_kpTwistedStarMap hn κ H c x,hx,mul_inv_cancel]
    rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
    obtain ⟨a,he⟩ := hk
    have he' : inl τ a * S = g := by rw [he,inv_mul_cancel_right]
    have hr' : IsRegularSemisimple (projection τ S) := by
      rw [show projection τ S = x^n from projection_kpTwistedStarMap hn κ H c x]
      exact hr
    refine ⟨fun t => (ε.val a : ℂ) * (ε.val (kpTwistedStarLiftRatio hn κ H c x t) : ℂ),
      fun t => by rw [norm_mul,Analysis.norm_finiteCharacter,Analysis.norm_finiteCharacter,one_mul],?_⟩
    rw [← hx,show θ g = (ε.val a : ℂ) * θ S by rw [← he',ha S hr' a],mul_left_comm,
      hs x hr,← finsum_subtype_eq_finsum_cond,← finsum_subtype_eq_finsum_cond,mul_finsum]
    apply finsum_congr
    intro t
    ring
  · intro f ft hm
    have hf : Integrable (fun x => b x * f x) η := by
      simpa only [smul_eq_mul] using (hb η).1.integrable_smul_right_of_hasCompactSupport
        f.continuous f.hasCompactSupport
    have hft : Integrable (fun x => ft x * θ x) ν := by
      simpa only [smul_eq_mul] using hl.integrable_smul_left_of_hasCompactSupport
        (𝕜 := ℂ) ft.continuous ft.hasCompactSupport
    have e := PowerTransfer.integral_transfer hn κ H c ε kpWeylTorusPowerIntegral hp.measurable ν
      f b ft θ 1 hf hft hm hc hcov h0 (fun x hx => by rw [one_mul]; exact hs x hx)
    rw [one_mul] at e
    rw [e, (hb η).2 f]
    simp only [mul_comm, η, τ]

end Langlands.KazhdanPatterson
