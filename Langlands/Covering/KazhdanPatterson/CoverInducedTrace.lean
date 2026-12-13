import Langlands.BaseChange.TwistedVanDijk.Proof

/-! # The trace of smooth induction in a compact factorization -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverInduced

open MeasureTheory Measure HarmonicAnalysis Induction BaseChange.TwistedVanDijk

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P K : Subgroup G} (hc : IsClosed (P : Set G)) (f : SchwartzBruhat G)

/-- The kernel before integration against the inducing representation. -/
def kernel (x y : G) : SchwartzBruhat P :=
  let e := (Homeomorph.mulLeft x⁻¹).trans (Homeomorph.mulRight y)
  ⟨fun p => f (x⁻¹ * p * y), f.locallyConstant.comp_continuous
    (e.continuous.comp continuous_subtype_val),
    HasCompactSupport.intro (hc.isClosedEmbedding_subtypeVal.isCompact_preimage
      (e.isCompact_preimage.mpr f.hasCompactSupport)) fun _ h => image_eq_zero_of_notMem_tsupport h⟩

theorem kernel_cov (p : P) (x y : G) :
    kernel hc f (p * x) y = Hecke.TestFunction.leftTranslate p (kernel hc f x y) := by
  apply Subtype.ext
  funext q
  change f (((p : G) * x)⁻¹ * q * y) = f (x⁻¹ * ((p : G)⁻¹ * q) * y)
  rw [mul_inv_rev, mul_assoc x⁻¹]

variable {J : OpenSubgroup G} (hf : f ∈ Hecke.TestFunction.biInvariant J.toSubgroup J.toSubgroup)

include hf in
theorem kernel_left (x y : G) (j : J) : kernel hc f (x * j) y = kernel hc f x y := by
  apply Subtype.ext
  funext p
  change f ((x * (j : G))⁻¹ * p * y) = f (x⁻¹ * p * y)
  rw [mul_inv_rev, mul_assoc (j : G)⁻¹ x⁻¹, mul_assoc (j : G)⁻¹]
  exact hf.1 (j⁻¹ : J) _

include hf in
theorem kernel_right (x y : G) (j : J) : kernel hc f x (y * j) = kernel hc f x y := by
  apply Subtype.ext
  funext p
  change f (x⁻¹ * p * (y * (j : G))) = f (x⁻¹ * p * y)
  rw [← mul_assoc]
  exact hf.2 j _

variable [T2Space G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [TotallyDisconnectedSpace G]
  [LocallyCompactSpace P] [CompactSpace K]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ P V} (hρ : IsAdmissible ρ)

local instance subgroupMeas (H : Subgroup G) : MeasurableSpace H := borel H
local instance subgroupBorel (H : Subgroup G) : BorelSpace H := ⟨rfl⟩
local instance subgroupSC (H : Subgroup G) : SecondCountableTopology H :=
  TopologicalSpace.Subtype.secondCountableTopology (H : Set G)

variable (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure P) [ν.IsHaarMeasure]
  (κ : Measure K) [κ.IsHaarMeasure]

theorem trace_induced (hπ : IsAdmissible (smoothInduced P ρ))
    (hi : μ = (ν.prod κ).map (fun z => (z.1 : G) * z.2)) :
    Character.distribution μ (smoothInduced P ρ) hπ f =
      ∫ k, Character.distribution ν ρ hρ (kernel hc f k k) ∂κ := by
  classical
  obtain ⟨J, -, -, hJ⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} ⊤
  have hf := hJ f (Finset.mem_singleton_self f)
  let H := J.toSubgroup.subgroupOf K
  have hH : IsOpen (H : Set K) := J.isOpen.preimage continuous_subtype_val
  have : Finite (K ⧸ H) := Subgroup.quotient_finite_of_isOpen _ hH
  let : Fintype (K ⧸ H) := Fintype.ofFinite _
  let r : K ⧸ H → G := fun i => (Quotient.out i : K).val
  let c : ℂ := κ.real (H : Set K)
  let W := fixedVectors (smoothInduced P ρ) J.toSubgroup
  have : FiniteDimensional ℂ W := hπ.2 J
  let R : W →ₗ[ℂ] (K ⧸ H → V) :=
    { toFun := fun ξ i => eval P ρ ξ.val (r i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let A (x y : G) := Hecke.integratedAction ν ρ hρ.1 (kernel hc f x y)
  let S₀ (b : K ⧸ H → V) (x : G) := ∑ i, c • A x (r i) (b i)
  have hcov (b : K ⧸ H → V) (p : P) (x : G) : S₀ b (p * x) = ρ p (S₀ b x) := by
    simp only [S₀, A, kernel_cov, Hecke.integratedAction_leftTranslate, _root_.map_sum, map_smul]
  have hfix (b : K ⧸ H → V) (j : J) (x : G) : S₀ b (x * j) = S₀ b x := by
    simp only [S₀, A, kernel_left hc f hf x _ j]
  let S : (K ⧸ H → V) →ₗ[ℂ] W :=
    { toFun := fun b => ⟨smoothFunctionOf P ρ (S₀ b) (hcov b) J (hfix b), fun j =>
        Subtype.ext (Subtype.ext (funext (hfix b j)))⟩
      map_add' := fun b b' => by
        refine Subtype.ext (Subtype.ext (Subtype.ext (funext fun x => ?_)))
        change S₀ (b + b') x = S₀ b x + S₀ b' x
        simp only [S₀, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun a b => by
        refine Subtype.ext (Subtype.ext (Subtype.ext (funext fun x => ?_)))
        change S₀ (a • b) x = a • S₀ b x
        simp only [S₀, Pi.smul_apply, map_smul, Finset.smul_sum, smul_comm a] }
  have hr := Hecke.integratedAction_range_le_fixedVectors μ _ hπ.1 hf
  rw [Character.distribution_eq_subspace μ _ hπ f W hr]
  have hfact : FiniteRankEnd.onSubspace (Hecke.integratedAction μ _ hπ.1 f) W hr = S ∘ₗ R := by
    apply LinearMap.ext
    intro ξ
    refine Subtype.ext (Subtype.ext (Subtype.ext (funext fun x => ?_)))
    apply Module.eval_apply_injective ℂ
    apply LinearMap.ext
    intro L
    let ev : SmoothFunctions P ρ →ₗ[ℂ] V :=
      { toFun := fun b => eval P ρ b x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let b := eval P ρ ξ.val
    let F (z : G) := f (x⁻¹ * z) * L (b z)
    have hb : IsLocallyConstant b := by
      obtain ⟨I, hI⟩ := exists_openSubgroup_eval_mul P ρ ξ.val
      exact isLocallyConstant_of_mul_right I.toSubgroup I.isOpen b (fun y k hk => hI ⟨k, hk⟩ y)
    have hF : Continuous F := (f.continuous.comp (continuous_const.mul continuous_id)).mul
      (hb.comp L).continuous
    let m (z : P × K) := (z.1 : G) * z.2
    have hm : Continuous m := (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
    have hiF : Integrable (fun z => F (m z)) (ν.prod κ) := by
      change Integrable (F ∘ m) (ν.prod κ)
      rw [← integrable_map_measure hF.aestronglyMeasurable hm.measurable.aemeasurable, ← hi]
      exact hF.integrable_of_hasCompactSupport
        (HasCompactSupport.intro ((Homeomorph.mulLeft x⁻¹).isCompact_preimage.mpr
          f.hasCompactSupport) fun z hz => by
            have hz' : x⁻¹ * z ∉ tsupport f := hz
            simp only [F, image_eq_zero_of_notMem_tsupport hz', zero_mul])
    have hinner (k : K) : (∫ p, F (m (p,k)) ∂ν) = L (A x k (b k)) := by
      unfold A
      rw [Hecke.integratedAction_dual]
      congr 1
      funext p
      change f (x⁻¹ * ((p : G) * k)) * L (b ((p : G) * k)) =
        f (x⁻¹ * (p : G) * k) * L (ρ p (b k))
      rw [mul_assoc, show b ((p : G) * k) = ρ p (b k) from ξ.val.val.property p k]
    have hsum : (∫ k : K, L (A x k (b k)) ∂κ) = ∑ i, c * L (A x (r i) (b (r i))) := by
      refine integral_eq_sum_quotient_out κ H hH.measurableSet _ ?_
      intro k j hj
      have he : b ((k : G) * j) = b k := congrArg (fun w => eval P ρ w k) (ξ.property ⟨_, hj⟩)
      simp only [Subgroup.coe_mul, he, A]
      rw [kernel_right hc f hf x k ⟨j, hj⟩]
    change (L ∘ₗ ev) (Hecke.integratedAction μ _ hπ.1 f ξ.val) = L (S₀ (R ξ) x)
    rw [Hecke.integratedAction_dual]
    change (∫ z, f z * L (b (x * z)) ∂μ) = _
    have he : (∫ z, f z * L (b (x * z)) ∂μ) = ∫ z, F z ∂μ := by
      rw [← integral_mul_left_eq_self F x]
      simp only [F, inv_mul_cancel_left]
    rw [he, hi, integral_map hm.measurable.aemeasurable hF.aestronglyMeasurable,
      integral_prod_symm _ hiF]
    simp_rw [hinner]
    rw [hsum]
    simp only [S₀, _root_.map_sum, map_smul, smul_eq_mul]
    rfl
  rw [hfact, ← FiniteRankEnd.trace_ofFactorization S R]
  let mat : K ⧸ H → K ⧸ H → finiteRankEnd V := fun i j =>
    c • Character.finiteRankIntegratedAction ν ρ hρ (kernel hc f (r i) (r j))
  have hmat : FiniteRankEnd.ofFactorization S R = FiniteRankEnd.blockOperator mat := by
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    funext i
    rw [FiniteRankEnd.blockOperator_apply]
    rfl
  rw [hmat, FiniteRankEnd.trace_blockOperator,
    integral_eq_sum_quotient_out κ H hH.measurableSet]
  · apply Finset.sum_congr rfl
    intro i _
    unfold mat
    rw [map_smul]
    rfl
  · intro k j hj
    simp only [Subgroup.coe_mul]
    rw [kernel_left hc f hf k _ ⟨j, hj⟩, kernel_right hc f hf k k ⟨j, hj⟩]

end Langlands.KazhdanPatterson.CoverInduced
