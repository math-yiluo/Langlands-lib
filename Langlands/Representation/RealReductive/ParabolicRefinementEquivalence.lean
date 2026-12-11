import Langlands.Representation.RealReductive.ParabolicRefinementIsometry
import Mathlib.Topology.PartitionOfUnity

/-! # The Hilbert-space equivalence for parabolic refinement -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)
  (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup) (νQ : Q.ComplexDual) (νP : P.ComplexDual)

local notation "P'" => P.refinement Q
local notation "σ'" => P.refinementCoefficient Q σ
local notation "ν'" => P.parabolicRefinementParameter Q νQ νP
local notation "τ" => Q.normalizedInduction σ νQ
local notation "K" => R.maximalCompact
local notation "K₀" => P.zeroLevi.maximalCompact

/-- On a continuous compact-picture vector the isometry is given by currying its covariant
extension. -/
theorem refinementIsometry_compactPictureVector {ψ : C(K, σ.Space)}
    (hψ : (P').IsCompactCovariant σ' ψ) :
    P.refinementIsometry Q σ νQ νP ((P').compactPictureVector ν' hψ) =
      P.compactPictureVector νP (P.isCompactCovariant_refinementOuterProfile Q
        (compactExtension_mul (ν := ν') hψ) (continuous_compactExtension hψ ψ.continuous)) := by
  have : SecondCountableTopologyEither K (Q.normalizedInductionSpace σ νQ) :=
    secondCountableTopologyEither_of_left _ _
  let e := P.refinementIsometry Q σ νQ νP
  let f := (P').compactExtension σ' ν' ψ
  let hf := compactExtension_mul (ν := ν') hψ
  let hc := continuous_compactExtension (ν := ν') hψ ψ.continuous
  let φ : C(K, Q.normalizedInductionSpace σ νQ) := P.refinementOuterProfile Q hf hc
  let hφ := P.isCompactCovariant_refinementOuterProfile Q hf hc
  let z := P.compactPictureVector νP hφ
  change e ((P').compactPictureVector ν' hψ) = z
  refine eq_of_forall_dist_le fun δ hδ => ?_
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  obtain ⟨F, hF⟩ := exists_forall_norm_sub_compactExtension_le (ν := ν') hψ
    R.isMaximalCompact.1 hε
  let hFcov := (P').apply_mul_inducing_of_mem_normalizedInductionSmooth σ' ν' F.2
  let hFc := continuous_of_mem_normalizedInductionSmooth F.2
  let Φ : C(K, Q.normalizedInductionSpace σ νQ) := P.refinementOuterProfile Q hFcov hFc
  have h₁ : ‖(P').normalizedInductionEmbed σ' ν' F - (P').compactPictureVector ν' hψ‖ ≤ ε := by
    refine norm_embed_sub_compactPictureVector_le F hψ hε.le fun k => ?_
    let a : σ.Space := F.1 k
    exact (congrArg (fun y : σ.Space => ‖a - y‖)
      (compactExtension_apply_compact (ν := ν') hψ k)).symm.trans_le (hF k k.2)
  have h₂ : ‖P.refinementSmoothMap Q σ νQ νP F - z‖ ≤ ε := by
    have hsup : ‖Φ - φ‖ ≤ ε := by
      refine (ContinuousMap.norm_le _ hε.le).mpr fun k => ?_
      let a := P.refinementSection Q hFc (k : G)
      let b := P.refinementSection Q hc (k : G)
      have hk : ‖a - b‖ ≤ ε :=
        (ContinuousMap.norm_le _ hε.le).mpr fun m =>
          hF _ (R.maximalCompact.mul_mem k.2 (P.zeroLeviCompactMap m).2)
      change ‖ContinuousMap.toLp 2 P.zeroLevi.maximalCompactHaar ℂ a -
        ContinuousMap.toLp 2 P.zeroLevi.maximalCompactHaar ℂ b‖ ≤ ε
      exact (congrArg norm ((ContinuousMap.toLp 2 P.zeroLevi.maximalCompactHaar ℂ).map_sub
        a b).symm).trans_le ((norm_toLp_maximalCompactHaar_le (σ := σ) (a - b)).trans hk)
    let L := ContinuousMap.toLp (E := Q.normalizedInductionSpace σ νQ) 2 R.maximalCompactHaar ℂ
    change ‖L Φ - L φ‖ ≤ ε
    have hmap : ‖L Φ - L φ‖ = ‖L (Φ - φ)‖ := congrArg norm (L.map_sub Φ φ).symm
    exact hmap.trans_le ((norm_toLp_maximalCompactHaar_le (σ := τ) (Φ - φ)).trans hsup)
  have he : e ((P').normalizedInductionEmbed σ' ν' F) = P.refinementSmoothMap Q σ νQ νP F :=
    P.refinementIsometry_embed Q σ νQ νP F
  calc
    _ ≤ dist (e ((P').compactPictureVector ν' hψ)) (e ((P').normalizedInductionEmbed σ' ν' F)) +
        dist (e ((P').normalizedInductionEmbed σ' ν' F)) z := dist_triangle _ _ _
    _ ≤ ε + ε := by
      refine add_le_add ((e.isometry.dist_eq _ _).trans_le ?_)
        ((congrArg (dist · z) he).trans_le ?_)
      · exact (dist_eq_norm _ _).trans_le ((norm_sub_rev _ _).trans_le h₁)
      · exact (dist_eq_norm _ _).trans_le h₂
    _ = δ := add_halves δ

private def jointSlice (Ψ : C(K × K₀, σ.Space)) (k : K) : C(K₀, σ.Space) :=
  ⟨fun b => Ψ (k, b), Ψ.continuous.comp (continuous_const.prodMk continuous_id)⟩

private theorem continuous_zeroLeviCompactMap : Continuous (P.zeroLeviCompactMap) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private def averagedSlice (Ψ : C(K × K₀, σ.Space)) (k : K) (m : K₀) : C(K₀, σ.Space) :=
  ⟨fun b => Ψ (k * P.zeroLeviCompactMap m, m⁻¹ * b),
    Ψ.continuous.comp (continuous_const.prodMk (continuous_const.mul continuous_id))⟩

private theorem continuous_averagedSlice (Ψ : C(K × K₀, σ.Space)) (k : K) :
    Continuous (P.averagedSlice Q σ Ψ k) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Ψ.continuous.comp
    ((continuous_const.mul (P.continuous_zeroLeviCompactMap.comp continuous_fst)).prodMk
      (continuous_fst.inv.mul continuous_snd))

private def refinementUncurry (Ψ : C(K × K₀, σ.Space)) : C(K, σ.Space) :=
  ⟨fun k => ∫ m : K₀, Ψ (k * P.zeroLeviCompactMap m, m⁻¹) ∂P.zeroLevi.maximalCompactHaar, by
    have : SecondCountableTopologyEither K₀ σ.Space := secondCountableTopologyEither_of_left _ _
    have := continuous_parametric_integral_of_continuous (μ := P.zeroLevi.maximalCompactHaar)
      (f := fun (k : K) (m : K₀) => Ψ (k * P.zeroLeviCompactMap m, m⁻¹))
      (Ψ.continuous.comp ((continuous_fst.mul
        (P.continuous_zeroLeviCompactMap.comp continuous_snd)).prodMk continuous_snd.inv))
      isCompact_univ
    simpa only [Measure.restrict_univ] using this⟩

private theorem refinementUncurry_apply_mul (Ψ : C(K × K₀, σ.Space)) (k : K) (b : K₀) :
    P.refinementUncurry Q σ Ψ (k * P.zeroLeviCompactMap b) =
      ∫ m : K₀, P.averagedSlice Q σ Ψ k m b ∂P.zeroLevi.maximalCompactHaar := by
  symm
  rw [← integral_mul_left_eq_self (fun m => P.averagedSlice Q σ Ψ k m b) b]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun m => by
    change Ψ (k * P.zeroLeviCompactMap (b * m), (b * m)⁻¹ * b) =
      Ψ (k * P.zeroLeviCompactMap b * P.zeroLeviCompactMap m, m⁻¹)
    rw [map_mul, mul_assoc, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

private theorem isCompactCovariant_refinementUncurry (Ψ : C(K × K₀, σ.Space))
    (hΨ : ∀ k, Q.IsCompactCovariant σ (P.jointSlice Q σ Ψ k)) :
    (P').IsCompactCovariant σ' (P.refinementUncurry Q σ Ψ) := by
  intro k m hmK hmM
  let n : Q.zeroLeviSubgroup := (P.refinementZeroLeviEquiv Q).symm ⟨m, hmM⟩
  let b : K₀ := ⟨n, by
    rw [P.zeroLevi_maximalCompact]
    exact hmK⟩
  change P.refinementUncurry Q σ Ψ (k * P.zeroLeviCompactMap b) =
    σ.action n⁻¹ (P.refinementUncurry Q σ Ψ k)
  let a := fun x : K₀ => P.averagedSlice Q σ Ψ k x 1
  have hac : Continuous a := (continuous_eval_const 1).comp (P.continuous_averagedSlice Q σ Ψ k)
  have ha : Integrable a P.zeroLevi.maximalCompactHaar :=
    hac.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint : (∫ x, a x ∂P.zeroLevi.maximalCompactHaar) = P.refinementUncurry Q σ Ψ k :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by
      change Ψ (k * P.zeroLeviCompactMap x, x⁻¹ * 1) = Ψ (k * P.zeroLeviCompactMap x, x⁻¹)
      rw [mul_one])
  rw [P.refinementUncurry_apply_mul, ← hint, ← (σ.action n⁻¹).integral_comp_comm ha]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change Ψ (k * P.zeroLeviCompactMap x, x⁻¹ * b) =
      σ.action n⁻¹ (Ψ (k * P.zeroLeviCompactMap x, x⁻¹ * 1))
    rw [mul_one]
    exact hΨ (k * P.zeroLeviCompactMap x) x⁻¹ n b.2 n.2

private def jointVector (Ψ : C(K × K₀, σ.Space))
    (hΨ : ∀ k, Q.IsCompactCovariant σ (P.jointSlice Q σ Ψ k)) :
    C(K, Q.normalizedInductionSpace σ νQ) :=
  ⟨fun k => Q.compactPictureVector νQ (hΨ k), by
    apply Continuous.subtype_mk
    exact (ContinuousMap.toLp 2 P.zeroLevi.maximalCompactHaar ℂ).continuous.comp
      (ContinuousMap.continuous_of_continuous_uncurry _ Ψ.continuous)⟩

private theorem refinementCurry_uncurry (Ψ : C(K × K₀, σ.Space))
    (hΨ : ∀ k, Q.IsCompactCovariant σ (P.jointSlice Q σ Ψ k)) (k : K) :
    let hψ := P.isCompactCovariant_refinementUncurry Q σ Ψ hΨ
    P.refinementCurry Q (compactExtension_mul (ν := ν') hψ)
        (continuous_compactExtension hψ (P.refinementUncurry Q σ Ψ).continuous) k =
      ∫ m : K₀, Q.normalizedInductionRep σ νQ (m : P.zeroLeviSubgroup)
        (P.jointVector Q σ νQ Ψ hΨ (k * P.zeroLeviCompactMap m))
        ∂P.zeroLevi.maximalCompactHaar := by
  intro hψ
  let ψ := P.refinementUncurry Q σ Ψ
  let hc := continuous_compactExtension (ν := ν') hψ ψ.continuous
  let μ := P.zeroLevi.maximalCompactHaar
  let a := P.averagedSlice Q σ Ψ k
  let L := ContinuousMap.toLp (E := σ.Space) 2 μ ℂ
  let J := (Q.normalizedInductionSpace σ νQ).subtypeL
  let f := fun m : K₀ => Q.normalizedInductionRep σ νQ (m : P.zeroLeviSubgroup)
    (P.jointVector Q σ νQ Ψ hΨ (k * P.zeroLeviCompactMap m))
  have : SecondCountableTopologyEither K₀ C(K₀, σ.Space) := secondCountableTopologyEither_of_left _ _
  have : SecondCountableTopologyEither K₀ (Q.normalizedInductionSpace σ νQ) :=
    secondCountableTopologyEither_of_left _ _
  have hac : Continuous a := P.continuous_averagedSlice Q σ Ψ k
  have ha : Integrable a μ := hac.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpair : Continuous fun m : K₀ => ((m : P.zeroLeviSubgroup),
      P.jointVector Q σ νQ Ψ hΨ (k * P.zeroLeviCompactMap m)) :=
    continuous_subtype_val.prodMk ((P.jointVector Q σ νQ Ψ hΨ).continuous.comp
      (continuous_const.mul P.continuous_zeroLeviCompactMap))
  have hfc : Continuous f := by
    have h := (τ).continuous_action.comp hpair
    exact h
  have hf : Integrable f μ :=
    hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : P.refinementSection Q hc (k : G) = ∫ m, a m ∂μ := by
    apply ContinuousMap.ext
    intro b
    change (P').compactExtension σ' ν' ψ ((k * P.zeroLeviCompactMap b : K) : G) =
      (ContinuousMap.evalCLM ℂ b) (∫ m, a m ∂μ)
    exact (compactExtension_apply_compact (ν := ν') hψ _).trans
      ((P.refinementUncurry_apply_mul Q σ Ψ k b).trans
        ((ContinuousMap.evalCLM ℂ b).integral_comp_comm ha))
  have he (m : K₀) : L (a m) = J (f m) := by
    let hm := hΨ (k * P.zeroLeviCompactMap m)
    let hm' := Q.isCompactCovariant_compactTranslate (ν := νQ) (m : P.zeroLeviSubgroup) hm
    have hact : f m = Q.compactPictureVector νQ hm' :=
      Q.normalizedInductionRep_compactPictureVector (ν := νQ) (m : P.zeroLeviSubgroup) hm
    have hslice : a m = Q.compactTranslate νQ (m : P.zeroLeviSubgroup) hm :=
      ContinuousMap.ext fun b => (Q.compactTranslate_apply_compact (ν := νQ) m hm b).symm
    have h : L (a m) = J (Q.compactPictureVector νQ hm') := congrArg L hslice
    exact h.trans (congrArg J hact).symm
  apply Subtype.ext
  change L (P.refinementSection Q hc (k : G)) = J (∫ m, f m ∂μ)
  refine (congrArg L hs).trans ((L.integral_comp_comm ha).symm.trans ?_)
  exact (integral_congr_ae (Filter.Eventually.of_forall he)).trans (J.integral_comp_comm hf)

private theorem sum_smul_sub {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (I : Finset ι) (c : ι → ℝ) (x : ι → E) (y : E) (hc : ∑ i ∈ I, c i = 1) :
    (∑ i ∈ I, c i • x i) - y = ∑ i ∈ I, c i • (x i - y) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc, one_smul]

set_option maxHeartbeats 800000 in
private theorem exists_jointVector_approx (Φ : C(K, Q.normalizedInductionSpace σ νQ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ψ : C(K × K₀, σ.Space)) (hΨ : ∀ k, Q.IsCompactCovariant σ (P.jointSlice Q σ Ψ k)),
      ∀ k, ‖P.jointVector Q σ νQ Ψ hΨ k - Φ k‖ ≤ ε := by
  classical
  have := R.t2Space
  let e := Q.normalizedInductionEmbed σ νQ
  let U (i : Q.normalizedInductionSmooth σ νQ) : Set K := {k | ‖e i - Φ k‖ < ε}
  have hU (i) : IsOpen (U i) := isOpen_lt ((continuous_const.sub Φ.continuous).norm) continuous_const
  have hcover : (univ : Set K) ⊆ ⋃ i, U i := by
    intro k _
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (Q.denseRange_normalizedInductionEmbed σ νQ) (Φ k) ε hε
    exact mem_iUnion.mpr ⟨i, (dist_eq_norm _ _).symm.trans_lt ((dist_comm _ _).trans_lt hi)⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hcover
  let I := ρ.locallyFinite.finite_nonempty_of_compact.toFinset
  have hsum (k : K) : ∑ i ∈ I, ρ i k = 1 := ρ.sum_finsupport' (mem_univ _) fun i hi =>
    (Set.Finite.mem_toFinset _).mpr ⟨k, (ρ.mem_finsupport k).mp hi⟩
  let β := Q.normalizedInductionCompactRestriction σ νQ
  let Ψ : C(K × K₀, σ.Space) :=
    ⟨fun p => ∑ i ∈ I, ρ i p.1 • β i p.2,
      continuous_finsetSum _ fun i _ =>
        ((ρ i).continuous.comp continuous_fst).smul ((β i).continuous.comp continuous_snd)⟩
  have hΨ (k : K) : Q.IsCompactCovariant σ (P.jointSlice Q σ Ψ k) := by
    intro b m hmK hmM
    let A := (σ.action ⟨m, hmM⟩⁻¹).restrictScalars ℝ
    change (∑ i ∈ I, ρ i k • β i (b * ⟨m, hmK⟩)) = A (∑ i ∈ I, ρ i k • β i b)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (congrArg (ρ i k • ·) (apply_mul_of_mem_normalizedInductionSmooth i.2 b m hmM)).trans
      (A.map_smul _ _).symm
  refine ⟨Ψ, hΨ, fun k => ?_⟩
  have he : P.jointVector Q σ νQ Ψ hΨ k = ∑ i ∈ I, ρ i k • e i := by
    apply Subtype.ext
    let L := (ContinuousMap.toLp (E := σ.Space) 2 P.zeroLevi.maximalCompactHaar ℂ).restrictScalars ℝ
    change L (P.jointSlice Q σ Ψ k) =
      Subtype.val (∑ i ∈ I, ρ i k • e i)
    have hs : P.jointSlice Q σ Ψ k = ∑ i ∈ I, ρ i k • β i := by
      apply ContinuousMap.ext
      intro b
      simp [jointSlice, Ψ]
    refine (congrArg L hs).trans ((map_sum L _ _).trans ?_)
    refine Eq.trans ?_ (Submodule.coe_sum (Q.normalizedInductionSpace σ νQ)
      (fun i => ρ i k • e i) I).symm
    exact Finset.sum_congr rfl fun i _ => L.map_smul (ρ i k) (β i)
  have hdiff := sum_smul_sub I (fun i => ρ i k) (fun i => e i) (Φ k) (hsum k)
  refine (congrArg (fun y => ‖y - Φ k‖) he).trans_le ((congrArg norm hdiff).trans_le ?_)
  calc
    _ ≤ ∑ i ∈ I, ‖ρ i k • (e i - Φ k)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I, ρ i k * ε := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : ρ i k = 0
      · simp [hi]
      have hik : k ∈ U i := hρ i (subset_tsupport _ hi)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg i k)]
      exact mul_le_mul_of_nonneg_left (le_of_lt hik) (ρ.nonneg i k)
    _ = ε := by rw [← Finset.sum_mul, hsum k, one_mul]

set_option maxHeartbeats 1600000 in
private theorem exists_refinementOuterProfile_approx
    (Φ : C(K, Q.normalizedInductionSpace σ νQ)) (hΦ : P.IsCompactCovariant τ Φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ψ : C(K, σ.Space)) (hψ : (P').IsCompactCovariant σ' ψ),
      ∀ k, ‖P.refinementOuterProfile Q (compactExtension_mul (ν := ν') hψ)
        (continuous_compactExtension hψ ψ.continuous) k - Φ k‖ ≤ δ := by
  obtain ⟨B, hB, hbound⟩ :=
    Q.exists_opNorm_normalizedInductionRep_le σ νQ P.zeroLevi.isMaximalCompact.1
  have hB₁ : 0 < B + 1 := add_pos_of_nonneg_of_pos hB zero_lt_one
  let ε := δ / (B + 1)
  have hε : 0 < ε := div_pos hδ hB₁
  obtain ⟨Ψ, hΨ, happrox⟩ := P.exists_jointVector_approx Q σ νQ Φ hε
  refine ⟨P.refinementUncurry Q σ Ψ, P.isCompactCovariant_refinementUncurry Q σ Ψ hΨ,
    fun k => ?_⟩
  let μ := P.zeroLevi.maximalCompactHaar
  let A := Q.normalizedInductionRep σ νQ
  let f := fun m : K₀ => A (m : P.zeroLeviSubgroup)
    (P.jointVector Q σ νQ Ψ hΨ (k * P.zeroLeviCompactMap m))
  have : SecondCountableTopologyEither K₀ (Q.normalizedInductionSpace σ νQ) :=
    secondCountableTopologyEither_of_left _ _
  have hpair : Continuous fun m : K₀ => ((m : P.zeroLeviSubgroup),
      P.jointVector Q σ νQ Ψ hΨ (k * P.zeroLeviCompactMap m)) :=
    continuous_subtype_val.prodMk ((P.jointVector Q σ νQ Ψ hΨ).continuous.comp
      (continuous_const.mul P.continuous_zeroLeviCompactMap))
  have hfc : Continuous f := by
    have h := (τ).continuous_action.comp hpair
    exact h
  have hf : Integrable f μ :=
    hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconst (m : K₀) : A (m : P.zeroLeviSubgroup) (Φ (k * P.zeroLeviCompactMap m)) = Φ k := by
    let m₀ : P.zeroLeviSubgroup := m
    have hcov : Φ (k * P.zeroLeviCompactMap m) = A m₀⁻¹ (Φ k) :=
      hΦ k m₀ (P.zeroLeviCompactMap m).2 m₀.2
    have hmul : A m₀ * A m₀⁻¹ = 1 :=
      (A.map_mul m₀ m₀⁻¹).symm.trans ((congrArg A (mul_inv_cancel m₀)).trans A.map_one)
    exact (congrArg (fun z => A m₀ z) hcov).trans
      (congrArg (fun (T : _ →L[ℂ] _) => T (Φ k)) hmul)
  have herr : ∀ᵐ m ∂μ, ‖f m - Φ k‖ ≤ B * ε :=
    Filter.Eventually.of_forall fun m => by
      let T := A (m : P.zeroLeviSubgroup)
      let z := P.jointVector Q σ νQ Ψ hΨ (k * P.zeroLeviCompactMap m)
      let y := Φ (k * P.zeroLeviCompactMap m)
      have hsub : f m - Φ k = T (z - y) :=
        (congrArg (f m - ·) (hconst m).symm).trans (T.map_sub z y).symm
      exact (congrArg norm hsub).trans_le ((T.le_opNorm _).trans
        (mul_le_mul (hbound _ m.2) (happrox _) (norm_nonneg _) hB))
  have hint : (∫ m, f m ∂μ) - Φ k = ∫ m, (f m - Φ k) ∂μ := by
    rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul]
  have hb : B * ε ≤ δ := calc
    B * ε ≤ (B + 1) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
    _ = δ := (mul_comm _ _).trans ((eq_div_iff hB₁.ne').mp rfl)
  calc
    _ = ‖(∫ m, f m ∂μ) - Φ k‖ := congrArg (fun z => ‖z - Φ k‖)
      (P.refinementCurry_uncurry Q σ νQ νP Ψ hΨ k)
    _ = ‖∫ m, (f m - Φ k) ∂μ‖ := congrArg norm hint
    _ ≤ B * ε := by simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const herr
    _ ≤ δ := hb

set_option maxHeartbeats 800000 in
/-- The currying isometry has full range. -/
theorem surjective_refinementIsometry :
    Function.Surjective (P.refinementIsometry Q σ νQ νP) := by
  let e := P.refinementIsometry Q σ νQ νP
  have hclosed : IsClosed (range e) := e.isometry.isClosedEmbedding.isClosed_range
  intro y
  refine closure_minimal ?_ hclosed (P.denseRange_normalizedInductionEmbed τ νP y)
  rintro _ ⟨F, rfl⟩
  let Φ : C(K, Q.normalizedInductionSpace σ νQ) :=
    P.normalizedInductionCompactRestriction τ νP F
  have hΦ : P.IsCompactCovariant τ Φ :=
    fun k m hk hm => apply_mul_of_mem_normalizedInductionSmooth F.2 k m hm
  change P.compactPictureVector νP hΦ ∈ range e
  refine hclosed.closure_eq.le (Metric.mem_closure_iff.mpr fun δ hδ => ?_)
  obtain ⟨ψ, hψ, happrox⟩ := P.exists_refinementOuterProfile_approx Q σ νQ νP Φ hΦ (half_pos hδ)
  let x := (P').compactPictureVector ν' hψ
  let hc := continuous_compactExtension (ν := ν') hψ ψ.continuous
  let hf := compactExtension_mul (ν := ν') hψ
  let φ := P.refinementOuterProfile Q hf hc
  let hφ := P.isCompactCovariant_refinementOuterProfile Q hf hc
  refine ⟨e x, mem_range_self x, ?_⟩
  have hsup : ‖φ - Φ‖ ≤ δ / 2 :=
    (ContinuousMap.norm_le _ (half_pos hδ).le).mpr happrox
  have hdist : ‖P.compactPictureVector νP hφ - P.compactPictureVector νP hΦ‖ ≤ δ / 2 := by
    let L := ContinuousMap.toLp (E := Q.normalizedInductionSpace σ νQ) 2 R.maximalCompactHaar ℂ
    change ‖L φ - L Φ‖ ≤ δ / 2
    exact (congrArg norm (L.map_sub φ Φ).symm).trans_le
      ((norm_toLp_maximalCompactHaar_le (σ := τ) (φ - Φ)).trans hsup)
  have he : e x = P.compactPictureVector νP hφ :=
    P.refinementIsometry_compactPictureVector Q σ νQ νP hψ
  exact ((congrArg (dist (P.compactPictureVector νP hΦ)) he).trans
    ((dist_comm _ _).trans (dist_eq_norm _ _))).trans_lt (hdist.trans_lt (half_lt_self hδ))

/-- Induction from the refining parabolic is isometrically equivalent to iterated induction. -/
def refinementEquivalence :
    (P').normalizedInductionSpace σ' ν' ≃ₗᵢ[ℂ] P.normalizedInductionSpace τ νP :=
  LinearIsometryEquiv.ofSurjective (P.refinementIsometry Q σ νQ νP)
    (P.surjective_refinementIsometry Q σ νQ νP)

/-- The equivalence between direct and iterated induction commutes with the ambient group. -/
theorem refinementEquivalence_intertwines (g : G) (F : (P').normalizedInductionSpace σ' ν') :
    P.refinementEquivalence Q σ νQ νP ((P').normalizedInductionRep σ' ν' g F) =
      P.normalizedInductionRep τ νP g (P.refinementEquivalence Q σ νQ νP F) :=
  P.refinementIsometry_intertwines Q σ νQ νP g F

end Langlands.RealReductive.ParabolicPair
