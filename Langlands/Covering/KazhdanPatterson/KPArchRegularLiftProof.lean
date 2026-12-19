import Langlands.Covering.KazhdanPatterson.KPArchRegularLiftStatement
import Langlands.Covering.KazhdanPatterson.KPArchRegularPowerProof

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.ArchimedeanGL KPArchRadial JacquetLanglands
open BaseChange KTheory NumberField TraceFormula QuotientIntegration _root_.MeasureTheory
open GlobalClassFieldTheory.Reciprocity LocalClassField
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical Real _root_.Topology
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
  (x : GeneralLinear 2 K)
local notation "I" => NumberField.InfinitePlace K
local notation "B" => fun v : I => baseChange K (placeCompletion K (.inr v)) 2 x
local notation "L" => fun v : I => GeneralLinear 2 (placeCompletion K (.inr v))
local notation "Q" => fun v : I => LeftQuotient (glCentralizer ((B) v))
local notation "G" => InfiniteAdelicGL K 2
local notation "e" => infiniteCoordinates K 2
local notation "p" => kpPureArchimedeanProjection C.datum
local notation "Γ" => kpPureArchimedeanSubgroup C.datum
local notation "W" => fun y : GeneralLinear 2 K => ∏ v : I, (kpTracePlaceWeyl y (.inr v) : ℂ)

/-- The central correction does not affect the projection. -/
theorem kpArchCorrectedPower_projection (g : G) : p (kpArchCorrectedPower C g) = g ^ n := by
  apply (e).injective
  rw [map_pow]
  funext v
  let σ := C.datum.localCocycle (.inr v)
  let y := e g v
  change NormalizedTwoCocycle.Extension.projection σ
    (inl σ (kpArchRootSign n v y) * kpNthPowerLift σ n y) = y ^ n
  simp only [map_mul, NormalizedTwoCocycle.Extension.projection_inl, one_mul]
  exact projection_kpNthPowerLift σ n y

private theorem orbit_conj (v : I) (q : (Q) v) :
    linearOrbit x v q = MulAut.conj (Quotient.out q)⁻¹ ((B) v) := by
  rw [MulAut.conj_apply, inv_inv]
  exact (congrArg (linearOrbit x v) (Quotient.out_eq q)).symm

omit [NeZero n] in
private theorem orbit_sign (he : Even n) (ht : x.val.trace ≠ 0) (v : I) (q : (Q) v) :
    kpArchRootSign n v (linearOrbit x v q) = kpRankTwoTraceSigns he x ht (.inr v) := by
  let F := placeCompletion K (.inr v)
  let u := (Quotient.out q)⁻¹
  let g := linearOrbit x v q
  have hg : g = u * ((B) v) * u⁻¹ := orbit_conj x v q
  have htr : g.val.trace = algebraMap K F x.val.trace := by
    rw [hg]
    exact (Matrix.trace_units_conj u ((B) v).val).trans
      (AddMonoidHom.map_trace (algebraMap K F) x.val).symm
  have hd : g.det = ((B) v).det := by
    rw [hg, map_mul, map_mul, mul_comm u.det, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have ht' : g.val.trace ≠ 0 := htr.trans_ne ((map_ne_zero_iff (algebraMap K F) (algebraMap K F).injective).mpr ht)
  have hd' : -g.det = Units.map (algebraMap K F).toMonoidHom (-x.det) := by
    apply Units.ext
    rw [hd]
    change -(x.val.map (algebraMap K F)).det = algebraMap K F (-x.val.det)
    rw [map_neg, RingHom.map_det]
    rfl
  have ht'' : Units.mk0 g.val.trace ht' =
      Units.map (algebraMap K F).toMonoidHom (Units.mk0 x.val.trace ht) := Units.ext htr
  rw [kpArchRootSign, dite_eq_left he, dite_eq_left ht', kpRankTwoTraceSigns, kpTraceQuadraticSign,
    hd', ht'']

private theorem corrected_family (hx : IsRegularSemisimple (x ^ n)) :
    ∃ a, kpTraceStarFamily C x a ∧ ∀ q : ∀ v : I, (Q) v,
      kpArchCorrectedPower C ((e).symm fun v => linearOrbit x v (q v)) = jointStarOrbit C x a q := by
  have h : ∃ a, kpTraceStarFamily C x a ∧ ∀ v (q : (Q) v),
      kpArchRootSign n v (linearOrbit x v q) = a (.inr v) := by
    by_cases he : Even n
    · have ht := kpTrace_ne_zero_of_regular_even he x hx
      exact ⟨_, kpRankTwoTraceSigns_starFamily C he x hx ht, orbit_sign x he ht⟩
    · exact ⟨_, kpTraceStarFamily_of_odd C x (Nat.not_even_iff_odd.mp he),
        fun v q => by simp [kpArchRootSign, he]⟩
  obtain ⟨a, ha, hs⟩ := h
  refine ⟨a, ha, fun q => ?_⟩
  unfold kpArchCorrectedPower jointStarOrbit
  apply congrArg (kpArchAssembly C.datum)
  funext v
  simp [starOrbit, kpTraceDeterminantCorrection, hs]

private theorem orbit_weyl (v : I) (u : (L) v) :
    (√(‖(weylDiscriminant (MulAut.conj u ((B) v)) : v.Completion)‖ ^ v.mult) : ℂ) =
      (kpTracePlaceWeyl x (.inr v) : ℂ) := by
  rw [MulAut.conj_apply, weylDiscriminant_conj]
  have hn (a : K) : ‖algebraMap K v.Completion a‖ = v a := by
    rw [NumberField.InfinitePlace.Completion.algebraMap_apply,
      ← (WithAbs.equiv v.1).apply_symm_apply a]
    exact NumberField.InfinitePlace.Completion.norm_coe (v := v) _
  change (√(‖weylDiscriminant (Matrix.GeneralLinearGroup.map (algebraMap K v.Completion) x)‖ ^
    v.mult) : ℂ) = (√(v (weylDiscriminant x) ^ v.mult) : ℂ)
  rw [← map_weylDiscriminant, hn]

omit [NeZero n] in
private theorem orbit_weights (q : ∀ v : I, (Q) v) :
    let g := (e).symm fun v => linearOrbit x v (q v)
    kpArchRootWeyl g = (W) x ∧ kpArchRootWeyl (g ^ n) = (W) (x ^ n) := by
  dsimp only
  constructor
  · unfold kpArchRootWeyl
    rw [ContinuousMulEquiv.apply_symm_apply]
    apply Finset.prod_congr rfl
    intro v _
    rw [orbit_conj]
    exact orbit_weyl x v _
  · unfold kpArchRootWeyl
    rw [map_pow, ContinuousMulEquiv.apply_symm_apply]
    apply Finset.prod_congr rfl
    intro v _
    rw [Pi.pow_apply, orbit_conj, ← map_pow, ← map_pow]
    exact orbit_weyl (x ^ n) v _

private theorem orbit_weight_ne_zero (hx : IsRegularSemisimple x) : (W) x ≠ 0 := by
  have h := det_ordinaryWeylDifferential x hx
  have hne : weylDiscriminant x ≠ 0 := h.2 ▸ h.1.ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro v _
  change (√(v (weylDiscriminant x) ^ v.mult) : ℂ) ≠ 0
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pow_pos (v.pos_iff.mpr hne) _)).ne'

/-- A covering function determines weighted joint orbital integrals on the
ordinary group. Regular projected support also controls ordinary support. -/
theorem kpArchRegularLift : KPArchRegularLiftStatement := by
  intro K _ _ n _ hζ C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro Γ' e' p' b hb hs f
  have hp : Continuous p' :=
    (isFiniteCentralCover_kpPureArchimedeanProjection C.datum C.levels C.proj).isLocalHomeomorph.continuous
  have hc := hs.isCompact.image hp
  refine ⟨kpArchCorrectedPower_projection C, ?_, ?_⟩
  · intro hreg
    obtain ⟨hK, hsm⟩ := kpArchRegularPower K 2 n (NeZero.ne n) _ hc
      (by rintro _ ⟨y, hy, rfl⟩; exact hreg y hy)
    have hf (g : InfiniteAdelicGL K 2) (hg : g ^ n ∉ p' '' tsupport b) : f g = 0 := by
      apply mul_eq_zero_of_right
      by_contra h
      exact hg ⟨_, subset_tsupport b h, kpArchCorrectedPower_projection C g⟩
    refine ⟨?_, hsm f hf⟩
    change IsCompact (closure (Function.support f))
    apply hK.of_isClosed_subset isClosed_closure
    exact closure_minimal (fun g hg => Classical.byContradiction fun hn => hg (hf g hn)) hK.isClosed
  · intro x hx
    obtain ⟨a, ha, ha'⟩ := corrected_family C x hx
    refine ⟨a, ha, ?_⟩
    intro Q' F U w
    have hw : w x ≠ 0 := orbit_weight_ne_zero x (kpRegular_of_regular_pow hx)
    have hF : F = fun q => w (x ^ n) / w x * U q := by
      funext q
      dsimp only [F, f, kpArchRegularPullback, e']
      rw [(orbit_weights (n := n) x q).1, (orbit_weights (n := n) x q).2, ha' q]
    have hmatch (q : Q') : w x * F q = w (x ^ n) * U q := by
      rw [hF, ← mul_assoc, mul_div_cancel₀ _ hw]
    refine ⟨hmatch, ?_⟩
    intro _ _ μ _
    have hU : Continuous U := by
      apply hb.comp
      apply (continuous_kpArchAssembly C.datum C.levels).comp
      exact continuous_pi fun v => (continuous_starOrbit C x v _ hx).comp (continuous_apply v)
    have hcompact : HasCompactSupport U := by
      have ht : ∀ v : NumberField.InfinitePlace K,
          T2Space (LeftQuotient (glCentralizer (baseChange K (placeCompletion K (.inr v)) 2 x))) :=
        fun v => (orbitQuotient_topology x v).1
      have hproper := IsProperMap.pi_map (fun v => (proper_linearOrbit x v hx).2)
      apply HasCompactSupport.of_support_subset_isCompact
        (hproper.isCompact_preimage (hc.image e'.continuous))
      intro q hq
      let g := e'.symm fun v => linearOrbit x v (q v)
      have hg : b (kpArchCorrectedPower C g) ≠ 0 := by rw [ha' q]; exact hq
      refine ⟨g ^ n, ⟨_, subset_tsupport b hg, kpArchCorrectedPower_projection C g⟩, ?_⟩
      change e' (g ^ n) = _
      rw [map_pow, show g = e'.symm (fun v => linearOrbit x v (q v)) from rfl,
         ContinuousMulEquiv.apply_symm_apply]
      rfl
    have hu := hU.integrable_of_hasCompactSupport (μ := μ) hcompact
    refine ⟨hF.symm ▸ hu.const_mul _, hu, ?_⟩
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hmatch)

end Langlands.KazhdanPatterson
