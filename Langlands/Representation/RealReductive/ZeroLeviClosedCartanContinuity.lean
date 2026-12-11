import Langlands.Global.EisensteinEvaluationMatrix
import Langlands.Representation.RealReductive.ClosedCartanQuotient
import Langlands.Representation.RealReductive.CompactTranslateSpherical

/-! # Continuity of equivariant coefficient maps from closed split restrictions -/

set_option autoImplicit false

noncomputable section

open Filter Module Topology

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- Continuity of the closed split restrictions of a compact-equivariant map
implies continuity of its images on the entire zero Levi. -/
def ZeroLeviClosedCartanContinuityStatement : Prop :=
  ∀ (Q : ParabolicPair P.zeroLevi), Q.IsMinimal →
    ∀ (f : G → ℂ), IsKBifiniteFunction R f → Continuous f →
      ∀ L : compactTranslateSpace R f →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ),
        (∀ (k₁ k₂ : P.zeroLevi.maximalCompact) w,
          L (compactTranslateRepresentation f (P.zeroLeviCompactMap k₁, P.zeroLeviCompactMap k₂) w) =
            biTranslate (k₁ : P.zeroLeviSubgroup)⁻¹ (k₂ : P.zeroLeviSubgroup) (L w)) →
        (∀ w, ContinuousOn (fun H => L w (Q.splitPartExp H : P.zeroLeviSubgroup))
          Q.closedPositiveChamber) →
        ∀ w, Continuous (L w)

set_option maxHeartbeats 600000 in
private theorem exists_closedCartanCompactTranslateCoordinates
    (Q : ParabolicPair P.zeroLevi) (f : G → ℂ) (hK : IsKBifiniteFunction R f)
    (hf : Continuous f) (w : compactTranslateSpace R f) :
    let V := compactTranslateSpace R f
    let ι := Fin (finrank ℂ V)
    let D := P.zeroLevi.maximalCompact × Q.closedPositiveChamber × P.zeroLevi.maximalCompact
    ∃ (v : ι → V) (c : ι → D → ℂ), (∀ i, Continuous (c i)) ∧
      ∀ (L : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)),
        (∀ (k₁ k₂ : P.zeroLevi.maximalCompact) w',
          L (compactTranslateRepresentation f (P.zeroLeviCompactMap k₁, P.zeroLeviCompactMap k₂) w') =
            biTranslate (k₁ : P.zeroLeviSubgroup)⁻¹ (k₂ : P.zeroLeviSubgroup) (L w')) →
        L w ∘ Q.closedCartanMap =
          fun a : D => ∑ i, c i a * L (v i) (Q.splitPartExp a.2.1.val : P.zeroLeviSubgroup) := by
  classical
  let V := compactTranslateSpace R f
  let _ : FiniteDimensional ℂ V := hK
  have hw : Continuous (w : G → ℂ) := by
    have hmem {g : G → ℂ} (hg : g ∈ compactTranslateSpace R f) : Continuous g := by
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨k, rfl⟩ := hg
        exact hf.comp ((continuous_const.mul continuous_id).mul continuous_const)
      | zero => exact continuous_const
      | add g g' hg hg' hc hc' => exact hc.add hc'
      | smul c g hg hc => exact continuous_const.smul hc
    exact hmem w.property
  obtain ⟨pts, e, he⟩ := Langlands.Global.EisensteinJet.exists_evaluationEquiv
    V.subtype (Submodule.injective_subtype V)
  let ι := Fin (finrank ℂ V)
  let v (i : ι) : V := e.symm (Pi.single i 1)
  let D := P.zeroLevi.maximalCompact × Q.closedPositiveChamber × P.zeroLevi.maximalCompact
  let u (a : D) : V := compactTranslateRepresentation f
    (P.zeroLeviCompactMap a.1⁻¹, P.zeroLeviCompactMap a.2.2) w
  let c (i : ι) (a : D) := e (u a) i
  have hc (i : ι) : Continuous (c i) := by
    have heq : c i = fun a : D => (w : G → ℂ)
        (((a.1 : P.zeroLeviSubgroup) : G) * pts i * (((a.2.2 : P.zeroLeviSubgroup) : G))) := by
      funext a
      dsimp only [c]
      rw [he]
      change (u a : G → ℂ) (pts i) = _
      simp only [u, compactTranslateRepresentation_apply, map_inv, Subgroup.coe_inv, inv_inv]
      rfl
    rw [heq]
    exact hw.comp
      (((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).mul continuous_const).mul
        (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  have hu (a : D) : u a = ∑ i, c i a • v i := by
    apply e.injective
    change e (u a) = e.toLinearMap (∑ i, c i a • v i)
    rw [map_sum]
    simp only [map_smul, LinearEquiv.coe_coe, v, LinearEquiv.apply_symm_apply]
    simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using ((Pi.basisFun ℂ ι).sum_repr (e (u a))).symm
  refine ⟨v, c, hc, fun L hequiv => ?_⟩
  funext a
  have heq : L (u a) (Q.splitPartExp a.2.1.val : P.zeroLeviSubgroup) =
      L w (Q.closedCartanMap a) := by
    simp only [u, hequiv, Subgroup.coe_inv, inv_inv, biTranslate_apply, closedCartanMap]
  rw [Function.comp_apply, ← heq, hu, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem zeroLeviClosedCartanContinuity : P.ZeroLeviClosedCartanContinuityStatement := by
  intro Q hQ f hK hf L hequiv hsplit w
  obtain ⟨v, c, hc, heq⟩ := P.exists_closedCartanCompactTranslateCoordinates Q f hK hf w
  apply (Q.closedCartanQuotient hQ).2.continuous_iff.mpr
  rw [heq L hequiv]
  exact continuous_finsetSum _ fun i _ => (hc i).mul
    ((hsplit (v i)).domRestrict.comp (continuous_fst.comp continuous_snd))

/-- Uniform convergence of equivariant coefficient maps on compact subsets of
the closed split chamber implies uniform convergence on compact subsets of the
zero Levi. -/
def ZeroLeviClosedCartanUniformConvergenceStatement : Prop :=
  ∀ (Q : ParabolicPair P.zeroLevi), Q.IsMinimal →
    ∀ (f : G → ℂ), IsKBifiniteFunction R f → Continuous f →
      let V := compactTranslateSpace R f
      ∀ (A : ℝ → V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ))
        (L : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)),
        (∀ (k₁ k₂ : P.zeroLevi.maximalCompact) w,
          L (compactTranslateRepresentation f (P.zeroLeviCompactMap k₁, P.zeroLeviCompactMap k₂) w) =
            biTranslate (k₁ : P.zeroLeviSubgroup)⁻¹ (k₂ : P.zeroLeviSubgroup) (L w)) →
        (∀ t (k₁ k₂ : P.zeroLevi.maximalCompact) w,
          A t (compactTranslateRepresentation f (P.zeroLeviCompactMap k₁, P.zeroLeviCompactMap k₂) w) =
            biTranslate (k₁ : P.zeroLeviSubgroup)⁻¹ (k₂ : P.zeroLeviSubgroup) (A t w)) →
        (∀ w (s : Set Q.closedPositiveChamber), IsCompact s →
          TendstoUniformlyOn (fun t H => A t w (Q.splitPartExp H.val : P.zeroLeviSubgroup))
            (fun H => L w (Q.splitPartExp H.val : P.zeroLeviSubgroup)) atTop s) →
        ∀ w (s : Set P.zeroLeviSubgroup), IsCompact s →
          TendstoUniformlyOn (fun t => A t w) (L w) atTop s

set_option maxHeartbeats 600000 in
theorem zeroLeviClosedCartanUniformConvergence : P.ZeroLeviClosedCartanUniformConvergenceStatement := by
  classical
  intro Q hQ f hK hf V A L hL hA hsplit w s hs
  obtain ⟨v, c, hc, heq⟩ := P.exists_closedCartanCompactTranslateCoordinates Q f hK hf w
  obtain ⟨hp, hq⟩ := Q.closedCartanQuotient hQ
  let D := P.zeroLevi.maximalCompact × Q.closedPositiveChamber × P.zeroLevi.maximalCompact
  let K : Set D := Q.closedCartanMap ⁻¹' s
  have hKc : IsCompact K := hp.isCompact_preimage hs
  let middle (a : D) : Q.closedPositiveChamber := a.2.1
  have hmid : Continuous middle := continuous_fst.comp continuous_snd
  let profile (B : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)) (i : Fin (finrank ℂ V)) (a : D) :=
    B (v i) (Q.splitPartExp (middle a).val : P.zeroLeviSubgroup)
  have hterm (i : Fin (finrank ℂ V)) :
      TendstoUniformlyOn (fun t a => c i a * profile (A t) i a)
        (fun a => c i a * profile L i a) atTop K := by
    have hprof : TendstoUniformlyOn (fun t => profile (A t) i) (profile L i) atTop K :=
      ((hsplit (v i) (middle '' K) (hKc.image hmid)).comp middle).mono
        (fun a ha => ⟨a, ha, rfl⟩)
    obtain ⟨M, hM⟩ := (hKc.image (hc i).norm).bddAbove
    let C := max 1 M
    have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hprof (ε / C) (div_pos hε hC)]
      with t ht a ha
    have hcoef : ‖c i a‖ ≤ C := (hM ⟨a, ha, rfl⟩).trans (le_max_right _ _)
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    apply (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_lt
    rw [← dist_eq_norm, mul_comm C, ← lt_div_iff₀ hC]
    exact ht a ha
  have hsum (I : Finset (Fin (finrank ℂ V))) :
      TendstoUniformlyOn (fun t a => ∑ i ∈ I, c i a * profile (A t) i a)
        (fun a => ∑ i ∈ I, c i a * profile L i a) atTop K := by
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (tendsto_const_nhds (x := (0 : ℂ))).tendstoUniformlyOn_const K
    | insert i I hi hI =>
        simp only [Finset.sum_insert hi]
        exact (hterm i).add hI
  have hpull : TendstoUniformlyOn (fun t => A t w ∘ Q.closedCartanMap)
      (L w ∘ Q.closedCartanMap) atTop K := by
    have heqA (t : ℝ) := heq (A t) (hA t)
    simp_rw [heq L hL, heqA]
    exact hsum Finset.univ
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hpull ε hε] with t ht x hx
  obtain ⟨a, rfl⟩ := hq.surjective x
  exact ht a hx

end Langlands.RealReductive.ParabolicPair
