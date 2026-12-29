import Langlands.Stabilization.Local.WeightedReal.CentralizerGerm
import Langlands.Stabilization.Local.WeightedReal.GermLeviProof
import Langlands.Stabilization.Local.Weighted.Expansions.RootExpansionProof

/-! # Collecting scaled centralizer factors in the real logarithmic chart -/

noncomputable section

open Classical Langlands.GMFamily Langlands.Stabilization.Local.Weighted
open scoped RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R T : Finset E} {a L K : Submodule ℝ E} {v : L → L} {m : L → ℚ} {ρ : E → E} {q : L → ℝ}

private lemma projected_scalars (L : Submodule ℝ E) (h : ∀ δ ∈ T, ∃ s : ℝ, ρ δ = s • δ) :
    ∃ q : L → ℝ, ∀ β, projectedRho L T ρ β = q β • β := by
  suffices hh : ∀ β, ∃ t : ℝ, projectedRho L T ρ β = t • β from Classical.axiomOfChoice hh
  intro β
  suffices hβ : projectedRho L T ρ β ∈ ℝ ∙ β by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hβ
    exact ⟨t, ht.symm⟩
  apply Submodule.sum_mem
  intro δ hδ
  obtain ⟨hd, rfl⟩ := Finset.mem_filter.mp hδ
  obtain ⟨t, ht⟩ := h δ hd
  exact Submodule.mem_span_singleton.mpr ⟨t, by
    rw [ht]
    exact (map_smul L.orthogonalProjectionOnto t δ).symm⟩

omit [FiniteDimensional ℝ E] in
private lemma pair_scale {β α : L} {r : ℚ} (h : β = (r : ℝ) • α) (x : L) :
    ⟪β, x⟫ = (r : ℝ) * ⟪α, x⟫ := by rw [h, real_inner_smul_left]

/-- For a chamber of the subsystem at `K`, positivity of a restricted centralizer root
is equivalent to membership of its chosen representative in the restricted chamber. -/
private lemma select_root (hv : RootRayAssignment R L T v m) (hk : K ≤ L)
    {S : Finset E} (hs : S ∈ parabolics (rootsAt R K) L) :
    restrictedRoots L (centralizerPositive L T S) =
      ((restrictedRoots L T).erase 0).filter fun β => v β ∈ restrictedRoots L S := by
  obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hs
  ext β
  constructor
  · intro hb
    obtain ⟨δ, hd, he⟩ := Finset.mem_image.mp hb
    obtain ⟨hdT, hn, α, hα, r, hr, heq⟩ := Finset.mem_filter.mp hd
    rw [he] at hn heq
    have hbT := Finset.mem_erase.mpr ⟨hn, show β ∈ restrictedRoots L T from
      Finset.mem_image.mpr ⟨δ, hdT, he⟩⟩
    refine Finset.mem_filter.mpr ⟨hbT, ?_⟩
    obtain ⟨hvb, hm, hmβ⟩ := hv β hbT
    obtain ⟨d, hd, hdv⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hvb).2
    obtain ⟨e, he, hea⟩ := Finset.mem_image.mp hα
    obtain ⟨heK, hex⟩ := Finset.mem_filter.mp he
    have hpair (y : L) : (m β : ℝ) * ⟪d, y.val⟫ = (r : ℝ) * ⟪e, y.val⟫ := by
      rw [← inner_restrictedRoot_subtype L d y, ← inner_restrictedRoot_subtype L e y,
        hdv, hea, ← pair_scale hmβ, ← pair_scale heq]
    have hmp : 0 < (m β : ℝ) := by exact_mod_cast hm
    refine Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd, ?_⟩, ?_⟩, hdv⟩
    · apply (restrictedRoot_eq_zero_iff_forall_inner K d).mpr
      intro y hy
      have h0 := (restrictedRoot_eq_zero_iff_forall_inner K e).mp (Finset.mem_filter.mp heK).2 y hy
      have h1 : (m β : ℝ) * ⟪d, y⟫ = (r : ℝ) * ⟪e, y⟫ := hpair ⟨y, hk hy⟩
      rw [h0, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hmp.ne'
    · have h1 : (m β : ℝ) * ⟪d, x⟫ = (r : ℝ) * ⟪e, x⟫ := hpair ⟨x, hx.1⟩
      exact pos_of_mul_pos_right (h1.symm ▸ mul_pos (by exact_mod_cast hr) hex) hmp.le
  · intro hb
    obtain ⟨hbT, hvS⟩ := Finset.mem_filter.mp hb
    obtain ⟨_, hm, he⟩ := hv β hbT
    obtain ⟨hn, hbT'⟩ := Finset.mem_erase.mp hbT
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hbT'
    exact Finset.mem_image.mpr ⟨δ, Finset.mem_filter.mpr ⟨hδ, hn, _, hvS, _, hm, he⟩, rfl⟩

/-- At fixed height, encode the collected logarithm in the vector coefficient
of the ambient family, using a constant base whose logarithm is one. -/
private lemma ray_product (hv : RootRayAssignment R L T v m)
    (hq : ∀ β, projectedRho L T ρ β = q β • β) (hk : K ≤ L) (H : regular R a)
    {S : Finset E} (hs : S ∈ parabolics (rootsAt R K) L) (Λ : StrongDual ℝ L) :
    centralizerProduct L T ρ (expRootBase (L.orthogonalProjectionOnto H.val.val)) S Λ =
      correctionFamily L (fun α => rayLog R a L T q v m H α • α) (fun _ => Real.exp 1) S Λ := by
  unfold centralizerProduct correctionFamily
  rw [select_root hv hk hs, ← Finset.prod_fiberwise_eq_prod_filter]
  refine Finset.prod_congr rfl fun α _ => ?_
  let μ := (2 : ℝ)⁻¹ • Λ
  unfold rootCorrection
  rw [← Complex.exp_sum, Real.log_exp, map_smul, smul_eq_mul]
  simp only [rayLog, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
  apply congrArg Complex.exp
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain ⟨hb, he⟩ := Finset.mem_filter.mp hβ
  have hb' : β = (m β : ℝ) • α := (hv β hb).2.2.trans (by rw [he])
  have hn : μ (projectedRho L T ρ β) = q β * ((m β : ℝ) * μ α) := by
    rw [hq, map_smul, smul_eq_mul, show μ β = (m β : ℝ) * μ α by
      exact (congrArg μ hb').trans (map_smul μ _ _)]
  dsimp only [μ] at hn
  rw [hn]
  simp only [Complex.ofReal_mul, Complex.ofReal_one]
  ring

private lemma ray_pair (hv : RootRayAssignment R L T v m) {β : L}
    (hβ : β ∈ (restrictedRoots L T).erase 0) (H : regular R a) :
    ⟪β, L.orthogonalProjectionOnto H.val.val⟫ = (m β : ℝ) * pullRoot a L (v β) H.val :=
  pair_scale (hv β hβ).2.2 _

private lemma ray_form (hR : IsRootSet R) (ha : IsLeviSpace R a) (hL : L ∈ leviSpaces R a)
    (hv : RootRayAssignment R L T v m) {β : L} (hβ : β ∈ (restrictedRoots L T).erase 0) :
    pullRoot a L (v β) ∈ projectedForms R a :=
  ((projectedCorrection_spec R a hR ha L hL (fun _ => 0) (fun _ => ⟨1, one_ne_zero⟩)).1
    (v β) (hv β hβ).1).1

private lemma ray_log_mem (hR : IsRootSet R) (ha : IsLeviSpace R a) (hL : L ∈ leviSpaces R a)
    (hv : RootRayAssignment R L T v m) (q : L → ℝ) (α : L) :
    (fun H => (rayLog R a L T q v m H α : ℂ)) ∈ logFunctions R a := by
  let b (β : L) (H : regular R a) : ℂ := Real.log (expRootBase (L.orthogonalProjectionOnto H.val.val) β)
  have he : (fun H => (rayLog R a L T q v m H α : ℂ)) =
      ∑ β ∈ (restrictedRoots L T).erase 0 with v β = α, ((q β * (m β : ℝ) : ℝ) : ℂ) • b β := by
    funext H
    simp only [rayLog, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, b]
  rw [he]
  apply (logFunctions R a).sum_mem
  intro β hb
  have hβ := (Finset.mem_filter.mp hb).1
  apply (logFunctions R a).smul_mem
  have hm : 0 < (m β : ℝ) := by exact_mod_cast (hv β hβ).2.1
  apply Algebra.subset_adjoin
  refine ⟨⟨_, ray_form hR ha hL hv hβ⟩, ⟨_, hm.ne'⟩, ?_⟩
  funext H
  simp only [b, expRootBase, ray_pair hv hβ H, factor]

private lemma ray_gram_mem (hlog : ∀ α, (fun H => (rayLog R a L T q v m H α : ℂ)) ∈
    logFunctions R a) (K : Submodule ℝ E) : rayGramSum R a L K T q v m ∈ logFunctions R a := by
  let U := (restrictedRoots L (rootsAt R K)).erase 0
  let n := Module.finrank ℝ L - Module.finrank ℝ K
  let f (α : L) (H : regular R a) : ℂ := (rayLog R a L T q v m H α / 2 : ℝ)
  have hf (α : L) : f α ∈ logFunctions R a := by
    convert (logFunctions R a).smul_mem (hlog α) ((2 : ℂ)⁻¹) using 1
    funext H
    simp only [f, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [div_eq_mul_inv, mul_comm]
  let w (B : Finset L) : ℂ := gramVolume (fun α : B => (α : L))
  have he : rayGramSum R a L K T q v m = ∑ B ∈ U.powersetCard n, w B • (∏ α ∈ B, f α) := by
    funext H
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_apply]
    rfl
  rw [he]
  exact (logFunctions R a).sum_mem fun _ _ => (logFunctions R a).smul_mem
    ((logFunctions R a).prod_mem fun α _ => hf α) _

private lemma ray_value (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hL : L ∈ leviSpaces R a) (hv : RootRayAssignment R L T v m)
    (hq : ∀ β, projectedRho L T ρ β = q β • β) (hK : K ∈ leviSpaces R a) (hk : K ≤ L) :
    centralizerLeviValue R a L K T ρ = rayGramSum R a L K T q v m := by
  have hl := ((mem_leviSpaces_iff hR ha L).mp hL).2
  have hi : K ∈ leviSpaces R L := (mem_leviSpaces_iff hR hl K).mpr
    ⟨hk, ((mem_leviSpaces_iff hR ha K).mp hK).2⟩
  obtain ⟨hu, hlu, hcu, _⟩ := (germLevi.{u,0} R L hR hl (fun _ _ => 0)
    (fun _ _ => ⟨1, one_ne_zero⟩)).2 K hi
  funext H
  let p := rayLog R a L T q v m H
  let c := centralizerProduct L T ρ (expRootBase (L.orthogonalProjectionOnto H.val.val))
  let d := correctionFamily L (fun α => p α • α) (fun _ => Real.exp 1)
  have he : cM (rootsAt R K) L c = cM (rootsAt R K) L d := by
    funext Λ
    exact Finset.sum_congr rfl fun S hS => congrArg (· * (theta L S Λ)⁻¹)
      (ray_product hv hq hk H hS Λ)
  have hvd := Expansions.rootExpansion (rootsAt R K) L hu hlu p (fun _ => Real.exp 1)
  dsimp only at hvd
  rw [hcu] at hvd
  simp only [Real.log_exp, mul_one] at hvd
  change Langlands.Endoscopy.Weighted.familyZeroValue (rootsAt R K) L c = _
  unfold Langlands.Endoscopy.Weighted.familyZeroValue
  rw [he]
  exact hvd

/-- The projected centralizer coefficients in the logarithmic chart of MW V.6.2. -/
theorem centralizerGerm (R : Finset E) (a L : Submodule ℝ E) (T : Finset E) :
    CentralizerGermStatement R a L T := by
  intro hR ha hL hr
  constructor
  · choose! v hv m hm he using hr
    exact ⟨v, m, fun β hb => ⟨hv β hb, hm β hb, he β hb⟩⟩
  intro ρ hρ
  refine ⟨projected_scalars L hρ, ?_⟩
  intro q hq v m hv
  have hlog := ray_log_mem hR ha hL hv q
  refine ⟨?_, hlog, ?_, ?_⟩
  · intro H β hβ
    rw [ray_pair hv hβ H]
    have hm : 0 < (m β : ℝ) := by exact_mod_cast (hv β hβ).2.1
    exact mul_ne_zero hm.ne' (H.property _ (ray_form hR ha hL hv hβ))
  · rw [ray_value hR ha hL hv hq hL le_rfl]
    funext H
    simp [rayGramSum, Finset.powersetCard_zero, gramVolume, Matrix.det_isEmpty]
  · intro K hK hk
    have he := ray_value hR ha hL hv hq hK hk
    exact ⟨he, he.symm ▸ ray_gram_mem hlog K⟩

end Langlands.Stabilization.Local.WeightedReal.LogGerms
