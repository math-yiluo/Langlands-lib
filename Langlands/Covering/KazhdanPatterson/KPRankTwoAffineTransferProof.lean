import Langlands.Covering.KazhdanPatterson.KPRankTwoSlopeWeyl
import Langlands.Covering.KazhdanPatterson.KPRankTwoTraceSymbol
import Langlands.Covering.KazhdanPatterson.KPStarPullbackTest
import Langlands.HarmonicAnalysis.RowTensorDecompositionProof

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Filter
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open JacquetLanglands (IsRegularSemisimple)
open TraceFormula (orbitalIntegral twistedOrbitalIntegral twistedOrbitFunction)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

namespace RankTwoAffine

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ}
local notation "Mat" => Matrix (Fin 2) (Fin 2) F
local notation "M(" p ")" => (!![p.1, 1; p.2, p.1] : Mat)
local notation "G" => GeneralLinear 2 F
local notation "abv" => LocalField.residueNormalizedAbsoluteValue F

omit [CharZero F] in
private theorem continuous_entry (k : ℕ) (i j : Fin 2) :
    Continuous (fun p : F × F => (M(p)^k) i j) := by
  have h : Continuous fun p : F × F => M(p) := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  exact (continuous_apply j).comp ((continuous_apply i).comp (h.pow k))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem slope_ne (hn : (n : F) ≠ 0) {p : F × F} (hd : p.1 ^ 2 - p.2 ≠ 0)
    (hp : p.2 = 0 ∨ kpRankTwoSlope n p ≠ 0) : kpRankTwoSlope n p ≠ 0 := by
  rcases hp with h|h
  · have ha : p.1 ≠ 0 := fun h0 => hd (by simp [h0, h])
    cases n with
    | zero => simp at hn
    | succ k =>
      simpa only [kpRankTwoSlope, h, RankTwoPower.slope_zero_disc, Nat.cast_succ] using
        mul_ne_zero hn (pow_ne_zero k ha)
  · exact h

omit [CharZero F] in
open scoped WithZeroTopology in
private theorem abs_local {a : F} (ha : a ≠ 0) : ∀ᶠ b in 𝓝 a, abv b = abv a := by
  let v := ValuativeRel.valuation F
  have hv := v.ne_zero_iff.mpr ha
  have hc : Continuous v := IsValuativeTopology.continuous_valuation
  filter_upwards [(hc.tendsto a).eventually
    (WithZeroTopology.singleton_mem_nhds_of_ne_zero hv)] with b hb
  have he : v b = v a := hb
  have hval : FML.normalizedMultiplicativeValuation F b = FML.normalizedMultiplicativeValuation F a :=
    congrArg (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) he
  have hb0 := v.ne_zero_iff.mp (he ▸ hv : v b ≠ 0)
  rw [LocalField.residueNormalizedAbsoluteValue_of_ne_zero F hb0,
    LocalField.residueNormalizedAbsoluteValue_of_ne_zero F ha, hval]

private theorem local_data [NeZero n] (he : Even n) {p : F × F} (hd : p.1 ^ 2 - p.2 ≠ 0)
    (hs : kpRankTwoSlope n p ≠ 0) :
    ∃ (c : ℝ) (s : ℤˣ), ∀ᶠ q in 𝓝 p, kpRankTwoSlope n q ≠ 0 ∧
      ∀ x : G, kpRankTwoParameters x = q → IsRegularSemisimple (x ^ n) →
        kpWeylDiscriminantFactor (x ^ n) = c * kpWeylDiscriminantFactor x ∧ kpStarSign x = s := by
  have := LocalFieldTopology.t2Space F
  have ht : 2 * p.1 ≠ 0 := mul_ne_zero two_ne_zero fun h => hs (by
    simp only [kpRankTwoSlope, h, RankTwoPower.slope_zero_trace _ he])
  let d : F × F → F := fun q => q.1 ^ 2 - q.2
  let r : F × F → F := fun q => kpRankTwoSlope n q ^ 2 * d q / d q ^ n
  have hc : Continuous d := (continuous_fst.pow 2).sub continuous_snd
  have hb : Continuous (kpRankTwoSlope (F := F) n) := continuous_entry n 0 1
  have hr : ContinuousAt r p := ((hb.pow 2).mul hc).continuousAt.div
    (hc.pow n).continuousAt (pow_ne_zero n hd)
  have h0 : r p ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 2 hs) hd) (pow_ne_zero n hd)
  have hv : Continuous (fun q : F × F => 2 * q.1) := continuous_const.mul continuous_fst
  refine ⟨Real.sqrt (abv (r p)), kpQuadraticEntrySign (-(d p)) (2*p.1), ?_⟩
  filter_upwards [hb.continuousAt.eventually_ne hs, hr.eventually (abs_local h0),
    kpQuadraticEntrySign_eventually (neg_ne_zero.mpr hd) ht (hc.neg.tendsto p) (hv.tendsto p)]
    with q hq h1 h2
  refine ⟨hq, fun x hx hxreg => ⟨?_, ?_⟩⟩
  · rw [kpRankTwoSlopeWeyl x n hx, ← h1]
  · rw [kpRankTwoTraceSign (NeZero.ne n) he x hxreg, ← h2, ← hx]
    simp [kpRankTwoParameters, d]
    congr 1
    ring

private theorem compact_bound (hn : n ≠ 0) {V : Set (F × F)} (hV : IsCompact V)
    (hb : ∀ q ∈ V, kpRankTwoSlope n q ≠ 0) {C : Set G} (hC : IsCompact C) :
    ∃ K : Set G, IsCompact K ∧ ∀ x : G, kpRankTwoParameters x ∈ V → x ^ n ∈ C → x ∈ K := by
  have := LocalFieldTopology.t2Space F
  let R : (F × F) × G → Mat := fun z =>
    (kpRankTwoSlope n z.1)⁻¹ • (z.2.val - (M(z.1)^n) 0 0 • (1 : Mat)) + z.1.1 • (1 : Mat)
  have hA := (continuous_entry (F := F) n 0 0).comp (continuous_fst (Y := G))
  have hB : Continuous (fun z : (F × F) × G => kpRankTwoSlope n z.1) :=
    (continuous_entry n 0 1).comp continuous_fst
  have hy : Continuous (fun z : (F × F) × G => z.2.val) := Units.continuous_val.comp continuous_snd
  have hR : ContinuousOn R (V ×ˢ C) :=
    ((hB.continuousOn.inv₀ (fun z hz => hb _ hz.1)).smul
      (hy.sub (hA.smul continuous_const)).continuousOn).add
        (continuous_fst.fst.smul continuous_const).continuousOn
  let S := (R '' (V ×ˢ C)) ∩ {X : Mat | X ^ n ∈ Units.val '' C}
  have hS : IsCompact S := ((hV.prod hC).image_of_continuousOn hR).inter_right
    ((hC.image Units.continuous_val).isClosed.preimage (continuous_id.pow n))
  refine ⟨Units.val ⁻¹' S, ?_, ?_⟩
  · rw [(BaseChange.isEmbedding_generalLinear_val 2).isCompact_iff, Set.image_preimage_eq_of_subset]
    · exact hS
    rintro X ⟨-, y, hyC, he⟩
    have hu : IsUnit X := (isUnit_pow_iff hn).mp (he ▸ y.isUnit)
    exact ⟨hu.unit, hu.unit_spec⟩
  · intro x hx hxn
    refine ⟨⟨(kpRankTwoParameters x, x^n), ⟨hx,hxn⟩, ?_⟩, x^n, hxn, Units.val_pow_eq_pow_val _ _⟩
    simp only [R, RankTwoPower.pow_eq x n rfl, add_sub_cancel_left,
      inv_smul_smul₀ (hb _ hx), sub_add_cancel]

variable (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
local notation "σ" => κ.pointwiseMul (determinantTwist H 0)

omit [CharZero F] in
private theorem orbital (f : G → ℂ) (φ : (σ).Extension → ℂ)
    (x : G) (hx : IsRegularSemisimple (x ^ n))
    (h : ∀ y : G, kpRankTwoParameters y = kpRankTwoParameters x → IsRegularSemisimple (y ^ n) →
      (kpWeylDiscriminantFactor (y ^ n) : ℂ) * φ (kpTwistedStarMap hn κ H 0 y) =
        (kpWeylDiscriminantFactor y : ℂ) * f y) :
    KPHeckeIntegralIdentity σ f φ x (kpTwistedStarMap hn κ H 0 x) := by
  intro ν _ _
  unfold coverOrbitalIntegral orbitalIntegral twistedOrbitalIntegral
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  let g := Quotient.out q
  have hq : twistedOrbitFunction (MonoidHom.id _) x f q = f (g⁻¹ * x * g) := by
    exact congrArg (twistedOrbitFunction (MonoidHom.id _) x f) (Quotient.out_eq q).symm
  have he : (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
    simpa only [inv_inv] using (conj_pow (a := g⁻¹) (b := x) (i := n))
  have hr : IsRegularSemisimple ((g⁻¹ * x * g) ^ n) := by
    rw [he]
    exact BaseChange.isRegularSemisimple_conj hx g
  have hp : kpRankTwoParameters (g⁻¹ * x * g) = kpRankTwoParameters x := by
    unfold kpRankTwoParameters
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, Units.mul_inv, one_mul,
      Matrix.det_mul, Matrix.det_mul, mul_comm _ (g.val.det), ← mul_assoc g.val.det,
      ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul]
  have hh := h _ hp hr
  rw [he, kpWeylDiscriminantFactor_conj, kpWeylDiscriminantFactor_conj,
    kpTwistedStarMap_conj] at hh
  dsimp only
  rw [hq]
  exact hh

private theorem transfer [NeZero n] (he : Even n) (hA : ∀ z : rootsOfUnity n F, z ^ n = 1)
    (D : LocalSplitData (projection σ)) (φ : (σ).Extension → ℂ)
    {C : Set G} (hC : IsCompact C) (hφ : ∀ y, projection σ y ∉ C → φ y = 0)
    {p : F × F} (hd : p.1 ^ 2 - p.2 ≠ 0) (hs : kpRankTwoSlope n p ≠ 0) :
    letI := D.topology
    IsLocallyConstant φ → ∃ f : SchwartzBruhat G, ∀ᶠ q in 𝓝 p,
      ∀ x : G, kpRankTwoParameters x = q → IsRegularSemisimple (x ^ n) →
        KPHeckeIntegralIdentity σ f φ x (kpTwistedStarMap hn κ H 0 x) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.totallyDisconnectedSpace F
  have := LocalFieldTopology.generalLinear_t2Space F 2
  intro hl
  obtain ⟨c,s,hu⟩ := local_data he hd hs
  obtain ⟨V,hVc,hV,hp,hsub⟩ := exists_compact_clopen hu
  obtain ⟨K,hK,hmem⟩ := compact_bound (NeZero.ne n) hVc (fun q hq => (hsub hq).1) hC
  let S : G → (σ).Extension := fun x => inl σ (kpSignRootOfUnity he s) * kpNthPowerLift σ n x
  have hS : Continuous S := continuous_const.mul (continuous_kpNthPowerLift σ D hA)
  have hproj (x : G) : projection σ (S x) = x ^ n := by
    unfold S
    rw [map_mul, NormalizedTwoCocycle.Extension.projection_inl,
      one_mul, kpNthPowerLift, map_pow, NormalizedTwoCocycle.Extension.projection_sectionMap]
  have hπ : Continuous (kpRankTwoParameters (F := F)) := by
    have hv : Continuous (fun x : G => x.val) := Units.continuous_val
    exact (hv.matrix_trace.div_const _).prodMk
      (((hv.matrix_trace.div_const _).pow 2).sub hv.matrix_det)
  let U := kpRankTwoParameters ⁻¹' V
  let f₀ : G → ℂ := fun x => (c : ℂ) * φ (S x)
  have hf : IsLocallyConstant f₀ := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    filter_upwards [(hS.tendsto x).eventually (hl.eventually_eq _)] with y hy
    exact congrArg ((c : ℂ) * ·) hy
  have hloc : IsLocallyConstant (U.indicator f₀) :=
    ((⟨f₀, hf⟩ : LocallyConstant G ℂ).indicator (hV.preimage hπ)).isLocallyConstant
  have hk : HasCompactSupport (U.indicator f₀) := by
    refine HasCompactSupport.intro hK (fun x hx => ?_)
    by_cases h : x ∈ U
    · have hnot : projection σ (S x) ∉ C := by
        rw [hproj]
        exact fun h' => hx (hmem x h h')
      rw [Set.indicator_of_mem h]
      simp [f₀, hφ _ hnot]
    · exact Set.indicator_of_notMem h _
  let f : SchwartzBruhat G := ⟨_, hloc, hk⟩
  refine ⟨f, ?_⟩
  filter_upwards [hV.isOpen.mem_nhds hp] with q hq
  intro x hx hr
  refine orbital hn κ H f φ x hr (fun y hy hyreg => ?_)
  have hyq := hy.trans hx
  obtain ⟨hweyl, hsign⟩ := (hsub hq).2 y hyq hyreg
  have hstar : kpTwistedStarMap hn κ H 0 y = S y := by
    simp [kpTwistedStarMap, kpDeterminantStarCorrection, kpStarMap, he, hsign, S]
  have hfy : f y = (c : ℂ) * φ (S y) :=
    Set.indicator_of_mem (show y ∈ U by simpa only [U, Set.mem_preimage, hyq] using hq) f₀
  rw [hfy, hweyl, hstar, Complex.ofReal_mul]
  ring

end RankTwoAffine

set_option maxHeartbeats 1500000 in
theorem kpRankTwoAffineTransfer : KPRankTwoAffineTransferStatement := by
  intro F _ _ _ _ _ n hne he hζ hn hA H hH hc ψ hψ K G D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F 2
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro ft p hd hp
  let φ : G.Extension → ℂ := fun y => (n : ℂ)⁻¹ * ∑ᶠ z : rootsOfUnity n F,
    (ε.val z : ℂ) * ft (inl G z * y)
  have hC : IsCompact (projection G '' tsupport ft) :=
    ft.hasCompactSupport.image D.continuous_projection
  refine RankTwoAffine.transfer hn K H he hA D φ hC ?_ hd (RankTwoAffine.slope_ne hn hd hp) ?_
  · intro y hy
    have hv (z : rootsOfUnity n F) : ft (inl G z * y) = 0 := by
      by_contra h
      apply hy
      exact ⟨_, subset_tsupport ft h, by simp⟩
    simp [φ, hv]
  · refine (IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_
    have heq : ∀ᶠ u in 𝓝 y, ∀ z : rootsOfUnity n F, ft (inl G z * u) = ft (inl G z * y) := by
      refine eventually_all.mpr fun z => ?_
      have h : Continuous fun u => inl G z * u := continuous_const.mul continuous_id
      exact (h.tendsto y).eventually (ft.locallyConstant.eventually_eq _)
    filter_upwards [heq] with u hu
    change ∀ z : rootsOfUnity n F, ft (inl G z * u) = ft (inl G z * y) at hu
    simp only [φ, hu]

end Langlands.KazhdanPatterson
