import Langlands.Representation.Plancherel.CompactIntertwiningQuotientDecay
import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.Group.OpenHomLeftQuotient

/-! # Moving a bound for the standard intertwining integral under an automorphism -/

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure Topology Filter
open scoped NNReal

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open Aubert.General Aubert.General.GroupTransport Plancherel Plancherel.StandardIntertwining
open QuotientIntegration

section Quotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  {μ : Measure G} {η : Measure H} [IsHaarMeasure η] [η.Regular] [IsMulRightInvariant η]
  {ν : Measure (LeftQuotient H)}

private theorem move_bound (hH : IsClosed (H : Set G)) (hν : IsCompatible H μ η ν)
    (A : G ≃ₜ* G) (hA : ∀ x, x ∈ H ↔ A x ∈ H)
    {W : LeftQuotient H → ℝ} (hW : Integrable W ν) :
    ∃ a : LeftQuotient H → LeftQuotient H,
      (∀ x, a (leftQuotientMap H x) = leftQuotientMap H (A x)) ∧ Integrable (W ∘ a) ν := by
  let a := leftQuotientHomeomorphOfOpenHom A.toMonoidHom H H (Subgroup.ext hA)
    A.continuous A.toHomeomorph.isOpenMap (fun y => ⟨A.symm y, by change y * (A (A.symm y))⁻¹ ∈ H; simp⟩)
  have ha (x : G) : a (leftQuotientMap H x) = leftQuotientMap H (A x) := rfl
  have hinv (g : G) : MeasurePreserving (rightTranslate H g) (ν.map a) (ν.map a) := by
    have he : rightTranslate H g ∘ a = a ∘ rightTranslate H (A.symm g) := by
      funext q
      induction q using Quotient.inductionOn with
      | h x =>
        change leftQuotientMap H (A x * g) = leftQuotientMap H (A (x * A.symm g))
        rw [map_mul, A.apply_symm_apply]
    refine ⟨(rightTranslate H g).measurable, ?_⟩
    rw [Measure.map_map (rightTranslate H g).measurable a.measurable, he,
      ← Measure.map_map a.measurable (rightTranslate H (A.symm g)).measurable,
      (hν.right_invariant _).map_eq]
  let : ν.Regular := hν.regular
  let : (ν.map a).Regular := Measure.Regular.map a
  obtain ⟨c,_,hc⟩ := exists_pos_smul_eq_of_rightInvariant_quotient H hH η (ν.map a) ν
    ((Measure.map_ne_zero_iff a.measurable.aemeasurable).mpr hν.nonzero) hν.nonzero hinv hν.right_invariant
  refine ⟨a,ha,Integrable.comp_measurable ?_ a.measurable⟩
  rw [hc]
  exact hW.smul_measure ENNReal.ofReal_ne_top

end Quotient

section Decay

variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  {P M U V : Subgroup G} (h : IsSemidirectDecomposition P M U) (K : OpenSubgroup G)
  (σ : QuotientSpace (U := U) V → V)

/-- A bound for the absolute character weight on the Levi coordinate. -/
def Majorant (d : M →* ℂˣ) (W : QuotientSpace (U := U) V → ℝ) : Prop :=
  ∀ q (p : P) (κ : K), (σ q : G) = (p : G) * (κ : G) → ‖(d (h.projection p) : ℂ)‖ ≤ W q

private theorem compact_correction (hK : IsCompact (K : Set G))
    (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
    (A : G ≃ₜ* G) (d : M →* ℂˣ) : ∃ C : ℝ, ∀ k : K, ∃ r : P, ∃ k' : K,
      A k = (r : G) * (k' : G) ∧ ‖(d (h.projection r)⁻¹ : ℂ)‖ ≤ C := by
  let S (r : P) := {x : G | (r : G)⁻¹ * x ∈ K}
  have hc : A '' (K : Set G) ⊆ ⋃ r, S r := by
    intro x _
    obtain ⟨r,k,rfl⟩ := hPK x
    exact Set.mem_iUnion.mpr ⟨r, by simp [S]⟩
  obtain ⟨t,ht⟩ := (hK.image A.continuous).elim_finite_subcover S
    (fun r => K.isOpen.preimage (continuous_const.mul continuous_id)) hc
  obtain ⟨C,hC⟩ := (t.finite_toSet.image (fun r => ‖(d (h.projection r)⁻¹ : ℂ)‖)).bddAbove
  refine ⟨C,fun k => ?_⟩
  obtain ⟨r,hr,hk⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_image_of_mem A k.property))
  exact ⟨r,⟨_,hk⟩,(mul_inv_cancel_left _ _).symm,hC ⟨r,hr,rfl⟩⟩

variable [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace (U.subgroupOf V)] [BorelSpace (U.subgroupOf V)]
  [MeasurableSpace (QuotientSpace (U := U) V)] [BorelSpace (QuotientSpace (U := U) V)]
  {μ : Measure V} {η : Measure (U.subgroupOf V)} [IsHaarMeasure η] [η.Regular] [IsMulRightInvariant η]
  {ν : Measure (QuotientSpace (U := U) V)}

/-- Pullback by a common automorphism of the Levi and radicals preserves the
existence of an integrable majorant, even if it moves the compact open. -/
theorem majorant_transport (hU : IsClosed (U : Set G)) (hV : IsClosed (V : Set G))
    (hK : IsCompact (K : Set G)) (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
    (hσ : ∀ q, Quotient.mk _ (σ q) = q) (hν : IsCompatible (U.subgroupOf V) μ η ν)
    (A : G ≃ₜ* G) (aP : ∀ x, x ∈ P ↔ A x ∈ P) (aM : ∀ x, x ∈ M ↔ A x ∈ M)
    (aU : ∀ x, x ∈ U ↔ A x ∈ U) (aV : ∀ x, x ∈ V ↔ A x ∈ V)
    (d : M →* ℂˣ) {W : QuotientSpace (U := U) V → ℝ} (hW : Integrable W ν)
    (hb : Majorant h K σ d W) :
    ∃ W', Integrable W' ν ∧ Majorant h K σ (d.comp (subgroupEquiv A aM).toMonoidHom) W' := by
  let : LocallyCompactSpace V := hV.locallyCompactSpace
  let H := U.subgroupOf V
  have hH : IsClosed (H : Set V) := hU.preimage continuous_subtype_val
  obtain ⟨a,ha,hi⟩ := move_bound hH hν (subgroupEquiv A aV) (fun x => aU x) hW
  obtain ⟨C,hC⟩ := compact_correction h K hK hPK A d
  refine ⟨_,hi.mul_const C,fun q p k hpk => ?_⟩
  obtain ⟨r,k',he,hc⟩ := hC k
  have hu : σ (a q) * (subgroupEquiv A aV (σ q))⁻¹ ∈ H := by
    apply QuotientGroup.rightRel_apply.mp
    apply Quotient.exact
    change leftQuotientMap H (subgroupEquiv A aV (σ q)) = leftQuotientMap H (σ (a q))
    rw [← ha]
    exact (congrArg a (hσ q)).trans (hσ _).symm
  let u : P := ⟨(σ (a q) : G) * (A (σ q))⁻¹, h.unipotent_le hu⟩
  have hp : h.projection u = 1 := (h.projection_eq_one_iff u).mpr hu
  have heq : (σ (a q) : G) = ((u * subgroupEquiv A aP p * r : P) : G) * (k' : G) := by
    change _ = (σ (a q) : G) * (A (σ q))⁻¹ * A p * (r : G) * (k' : G)
    rw [hpk,map_mul,he]
    group
  have hb' := hb (a q) _ _ heq
  rw [map_mul h.projection,map_mul h.projection,hp,one_mul,← projection_transport h h A aP aM aU] at hb'
  refine le_trans (le_of_eq ?_) (mul_le_mul hb' hc (norm_nonneg _) ((norm_nonneg _).trans hb'))
  rw [← norm_mul,← Units.val_mul,← map_mul,mul_inv_cancel_right]
  rfl

private theorem mean_le {n : ℕ} {x y B : ℝ} {f : ℕ → ℝ} (h : x ^ (n+1) = y * ∏ i ∈ Finset.range n, f i)
    (hy : 0 ≤ y) (hyB : y ≤ B) (hf : ∀ i, 0 ≤ f i) (hfB : ∀ i ∈ Finset.range n, f i ≤ B) : x ≤ B := by
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) (hy.trans hyB)
  rw [h,pow_succ']
  refine mul_le_mul hyB ?_ (Finset.prod_nonneg fun i _ => hf i) (hy.trans hyB)
  simpa only [Finset.prod_const,Finset.card_range] using (Finset.prod_le_prod₀
    (s := Finset.range n) (fun i _ => hf i) (g := fun _ => B) hfB)

variable {I : Type*} (ρ : I → (M →* ℝ≥0ˣ))

omit [T2Space G] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem shift_weight (δ : M →* ℂˣ) (b : M → M) (n : ℕ)
    (χ₀ χ w : unramifiedCharacters ρ) (m : M)
    (hw : ‖(w.val m : ℂ)‖ ^ (n+1) = ∏ i ∈ Finset.range (n+1), ‖(χ₀.val (b^[i] m) : ℂ)‖) :
    (‖(δ m : ℂ)‖ * ‖(χ.val m : ℂ)‖) ^ (n+1) =
      (‖(δ m : ℂ)‖ * ‖((χ₀ * (χ / w) ^ (n+1)).val m : ℂ)‖) *
        ∏ i ∈ Finset.range n, (‖(δ m : ℂ)‖ * ‖(χ₀.val (b^[i+1] m) : ℂ)‖) := by
  rw [Finset.prod_range_succ'] at hw
  rw [Function.iterate_zero_apply] at hw
  have he : (χ₀ * (χ / w) ^ (n+1)).val m = χ₀.val m * (χ.val m / w.val m) ^ (n+1) := by
    change χ₀.val m * ((χ / w).val ^ (n+1)) m = _
    rw [ContinuousMonoidHom.pow_apply]
    rfl
  rw [he, Units.val_mul,Units.val_pow_eq_pow_val,Units.val_div_eq_div_val,norm_mul,norm_pow,norm_div,
    div_pow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,mul_pow]
  have hw0 := pow_ne_zero (n+1) (norm_ne_zero_iff.mpr (Units.ne_zero (w.val m)))
  field_simp
  rw [hw,pow_succ]
  ring

/-- An open region of locally uniform decay containing every character with
absolute values prescribed by the geometric average over a given period. -/
theorem decay_average (hU : IsClosed (U : Set G)) (hV : IsClosed (V : Set G))
    (hK : IsCompact (K : Set G)) (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
    (hσ : ∀ q, Quotient.mk _ (σ q) = q) (hν : IsCompatible (U.subgroupOf V) μ η ν)
    (A : G ≃ₜ* G) (aP : ∀ x, x ∈ P ↔ A x ∈ P) (aM : ∀ x, x ∈ M ↔ A x ∈ M)
    (aU : ∀ x, x ∈ U ↔ A x ∈ U) (aV : ∀ x, x ∈ V ↔ A x ∈ V)
    (χ₀ : unramifiedCharacters ρ) {W : QuotientSpace (U := U) V → ℝ} (hW : Integrable W ν)
    {S : Set (unramifiedCharacters ρ)} (hχ₀ : χ₀ ∈ S)
    (hd : IsLocallyUniformQuotientDecayOn h hU K ρ V σ (fun _ => 1) W S)
    (k : ℕ) (hk : 0 < k) :
    ∃ Ω : Set (unramifiedCharacters ρ), IsOpen Ω ∧
      (∀ w : unramifiedCharacters ρ, (∀ m, ‖(w.val m : ℂ)‖ ^ k =
        ∏ i ∈ Finset.range k, ‖(χ₀.val ((subgroupEquiv A aM)^[i] m) : ℂ)‖) → w ∈ Ω) ∧
      ∃ W', Integrable W' ν ∧ IsLocallyUniformQuotientDecayOn h hU K ρ V σ (fun _ => 1) W' Ω := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨N,hN,C,hC⟩ := hd χ₀ hχ₀
  obtain ⟨B,hB,hBo,hχ⟩ := mem_nhds_iff.mp hN
  let b := subgroupEquiv A aM
  let δ := HaarModulus.closedHalfCharacter U hU M h.levi_le_normalizer
  let bi (i : ℕ) : M →* M :=
    { toFun := b^[i]
      map_one' := Function.iterate_fixed (map_one b) i
      map_mul' := by
        intro x y
        induction i with
        | zero => rfl
        | succ i ih => simp only [Function.iterate_succ_apply', ih, map_mul] }
  let d (i : ℕ) : M →* ℂˣ := δ * χ₀.val.toMonoidHom.comp (bi i)
  have hi (i : ℕ) : ∃ W', Integrable W' ν ∧ Majorant h K σ (d i) W' := by
    induction i with
    | zero =>
      refine ⟨_,hW.const_mul C,fun q p κ he => ?_⟩
      change ‖(↑(δ (h.projection p) * χ₀.val (h.projection p)) : ℂ)‖ ≤ C * W q
      rw [Units.val_mul,norm_mul]
      simpa only [mul_one] using hC χ₀ (hB hχ) q p κ he
    | succ i ih =>
      obtain ⟨Wi,hWi,hbi⟩ := ih
      have eq : d (i+1) = (d i).comp b.toMonoidHom := by
        ext m : 1
        change δ m * χ₀.val (b^[i+1] m) = δ (b m) * χ₀.val (b^[i] (b m))
        rw [Function.iterate_succ_apply,show δ m = δ (b m) from
          closedHalfCharacter_transport A aU aM hU hU h.levi_le_normalizer h.levi_le_normalizer m]
      rw [eq]
      exact majorant_transport h K σ hU hV hK hPK hσ hν A aP aM aU aV _ hWi hbi
  choose D hD hbd using hi
  let T := {w : unramifiedCharacters ρ | ∀ m, ‖(w.val m : ℂ)‖ ^ (n+1) =
    ∏ i ∈ Finset.range (n+1), ‖(χ₀.val (b^[i] m) : ℂ)‖}
  let Ω := ⋃ w ∈ T, (fun χ => χ₀ * (χ / w) ^ (n+1)) ⁻¹' B
  have hopen : IsOpen Ω := isOpen_biUnion fun w _ => hBo.preimage (by fun_prop)
  refine ⟨Ω,hopen,fun w hw => Set.mem_iUnion₂.mpr ⟨w,hw,by simpa using hχ⟩,
    fun q => |C * W q| + ∑ i ∈ Finset.range n, |D (i+1) q|,
    (hW.const_mul C).abs.add (integrable_finsetSum _ fun i _ => (hD _).abs), ?_⟩
  intro w hw
  refine ⟨Ω,hopen.mem_nhds hw,1,fun χ hχ' q p κ he => ?_⟩
  obtain ⟨w,hw,he'⟩ := Set.mem_iUnion₂.mp hχ'
  rw [one_mul,mul_one]
  apply mean_le (shift_weight ρ δ b n χ₀ χ w (h.projection p) (hw _)) (by positivity)
  · have hc := hC _ (hB he') q p κ he
    rw [mul_one] at hc
    exact hc.trans ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
  · intro i
    positivity
  · intro i hi
    have hb := hbd (i+1) q p κ he
    change ‖(↑(δ (h.projection p) * χ₀.val (b^[i+1] (h.projection p))) : ℂ)‖ ≤ _ at hb
    rw [Units.val_mul,norm_mul] at hb
    exact hb.trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |D (j+1) q|)
      (fun j _ => abs_nonneg _) hi).trans (le_add_of_nonneg_left (abs_nonneg _))))

end Decay
end Langlands.Stabilization.Local.WeightedPadic.StandardChart
