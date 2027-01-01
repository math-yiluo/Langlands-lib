import Langlands.Stabilization.Local.WeightedReal.CentralizerLimit
import Langlands.Stabilization.Local.WeightedReal.RootComparisonProof
import Langlands.LinearAlgebra.GMFamilyInducedValues
import Langlands.Stabilization.Local.Weighted.Expansions.RootExpansionProof

/-! # Real height limits by projection of factors and signed volumes -/

noncomputable section

open Classical Filter Langlands.GMFamily Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R T P Q : Finset E} {a L : Submodule ℝ E} {ρ : E → E} {δ γ : E}

private lemma individual_product (a : Submodule ℝ E) (T : Finset E) (ρ : E → E)
    (b : a → ℝ) (P : Finset E) (Λ : StrongDual ℝ a) :
    centralizerProduct a T ρ b P Λ = ∏ δ ∈ centralizerPositive a T P,
      Complex.exp (((2 : ℝ)⁻¹ • Λ) (restrictedRoot a (ρ δ)) *
        (Complex.I * Real.log (b (restrictedRoot a δ)))) := by
  have hm : ∀ δ ∈ centralizerPositive a T P,
      restrictedRoot a δ ∈ restrictedRoots a (centralizerPositive a T P) :=
    fun _ h => Finset.mem_image_of_mem _ h
  unfold centralizerProduct correctionFamily
  rw [← Finset.prod_fiberwise_of_maps_to hm]
  refine Finset.prod_congr rfl fun β hβ => ?_
  have hf : (centralizerPositive a T P).filter (fun δ => restrictedRoot a δ = β) =
      T.filter (fun δ => restrictedRoot a δ = β) := by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hβ
    ext δ
    simp only [centralizerPositive, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hd, he⟩
      exact ⟨⟨hd, by rw [he]; exact (Finset.mem_filter.mp hγ).2⟩, he⟩
  rw [hf, ← Complex.exp_sum]
  unfold rootCorrection projectedRho
  rw [map_sum, Complex.ofReal_sum, Finset.sum_mul]
  apply congrArg Complex.exp
  refine Finset.sum_congr rfl fun δ hd => ?_
  rw [(Finset.mem_filter.mp hd).2]

private lemma ambient_choice (hle : L ≤ a) (hr : RootsOnAmbientRays R a T)
    (hd : δ ∈ T) (hn : restrictedRoot L δ ≠ 0) :
    ∃ γ ∈ R, ∃ m : ℚ, 0 < m ∧ restrictedRoot a δ = (m : ℝ) • restrictedRoot a γ ∧
      restrictedRoot L δ = (m : ℝ) • restrictedRoot L γ := by
  have ha : restrictedRoot a δ ≠ 0 := by
    intro he
    apply hn
    rw [← restrictedRoot_nested hle δ, he]
    exact map_zero L.orthogonalProjectionOnto
  obtain ⟨α, hα, m, hm, he⟩ := hr _ (Finset.mem_erase.mpr ⟨ha, Finset.mem_image_of_mem _ hd⟩)
  obtain ⟨γ, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hα).2
  refine ⟨γ, hg, m, hm, he, ?_⟩
  rw [← restrictedRoot_nested hle δ, ← restrictedRoot_nested hle γ, he]
  exact map_smul L.orthogonalProjectionOnto _ _

private lemma positive_iff (hP : P ∈ parabolics R L) (hd : δ ∈ T)
    (hn : restrictedRoot L δ ≠ 0) (hg : γ ∈ R) {m : ℚ} (hm : 0 < m)
    (he : restrictedRoot L δ = (m : ℝ) • restrictedRoot L γ) :
    δ ∈ centralizerPositive L T P ↔ γ ∈ P := by
  obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hP
  constructor
  · intro hd'
    obtain ⟨_, _, β, hb, q, hq, heq⟩ := Finset.mem_filter.mp hd'
    obtain ⟨d, hp, rfl⟩ := Finset.mem_image.mp hb
    have hh := congrArg (fun v : L => ⟪v, (⟨x, hx.1⟩ : L)⟫) (he.symm.trans heq)
    simp only [real_inner_smul_left, inner_restrictedRoot_subtype] at hh
    refine Finset.mem_filter.mpr ⟨hg, pos_of_mul_pos_right ?_ (show 0 ≤ (m : ℝ) by positivity)⟩
    rw [hh]
    exact mul_pos (by exact_mod_cast hq) (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨hd, hn, _, Finset.mem_image_of_mem _ hp, m, hm, he⟩

private lemma surviving_roots (hR : IsRootSet R) (hle : L ≤ a) (hr : RootsOnAmbientRays R a T)
    (hP : P ∈ parabolics R L) (hQ : Q ∈ parabolics R a) (hpq : P ⊆ Q) :
    centralizerPositive L T P = (centralizerPositive a T Q).filter
      (fun δ => restrictedRoot L δ ≠ 0) := by
  ext δ
  rw [Finset.mem_filter]
  by_cases hd : δ ∈ T
  · by_cases hn : restrictedRoot L δ ≠ 0
    · obtain ⟨γ, hg, m, hm, he, hl⟩ := ambient_choice hle hr hd hn
      have ha : restrictedRoot a δ ≠ 0 := fun h => hn (by
        rw [← restrictedRoot_nested hle δ, h]; exact map_zero L.orthogonalProjectionOnto)
      rw [positive_iff hP hd hn hg hm hl, positive_iff hQ hd ha hg hm he, and_iff_left hn]
      refine ⟨fun h => hpq h, fun h => ?_⟩
      obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hP
      have hxg := (posSet_subset_iff_nonneg hR hQ ⟨x, hle hx.1⟩).mp hpq γ h
      refine Finset.mem_filter.mpr ⟨hg, lt_of_le_of_ne hxg (hx.2 γ hg ?_).symm⟩
      intro hz
      exact hn (by rw [hl, hz, smul_zero])
    · simp [centralizerPositive, hn]
  · simp [centralizerPositive, hd]

private lemma induced_product (hR : IsRootSet R) (hle : L ≤ a) (hr : RootsOnAmbientRays R a T)
    (hρ : ∀ δ ∈ T, ∃ s : ℝ, ρ δ = s • δ) (X : a) (hP : P ∈ parabolics R L) :
    inducedFamily R L a (centralizerProduct a T ρ (expRootBase X)) P =
      fineHeightProduct a L T ρ X P := by
  funext Λ
  have h := exists_fine_parabolic_extension hle hP
  unfold inducedFamily fineHeightProduct
  rw [dite_eq_left h, individual_product, surviving_roots hR hle hr hP h.choose_spec.1 h.choose_spec.2,
    Finset.prod_filter_of_ne]
  · refine Finset.prod_congr rfl fun δ _ => ?_
    have hh : ((2 : ℝ)⁻¹ • extendParam L a Λ) (restrictedRoot a (ρ δ)) =
        ((2 : ℝ)⁻¹ • Λ) (restrictedRoot L (ρ δ)) :=
      congrArg ((2 : ℝ)⁻¹ • Λ) (restrictedRoot_nested hle (ρ δ))
    rw [hh]
  · intro δ hd hne he
    obtain ⟨s, hs⟩ := hρ δ (Finset.mem_filter.mp hd).1
    have hz : restrictedRoot L (ρ δ) = 0 := by
      rw [hs, show restrictedRoot L (s • δ) = s • restrictedRoot L δ from
        map_smul L.orthogonalProjectionOnto s δ, he, smul_zero]
    exact hne (by simp [hz])

private lemma height_pair (hle : L ≤ a) (Y : L) (δ : E) :
    ⟪restrictedRoot a δ, restrictedRoot a Y.val⟫ = ⟪restrictedRoot L δ, Y⟫ := by
  have he : restrictedRoot a Y.val = (⟨Y.val, hle Y.prop⟩ : a) :=
    a.orthogonalProjectionOnto_mem_subspace_eq_self ⟨Y.val, hle Y.prop⟩
  rw [he, inner_restrictedRoot_subtype, inner_restrictedRoot_subtype]

private lemma at_height (hle : L ≤ a) (T : Finset E) (ρ : E → E) (Y : L) (P : Finset E)
    (Λ : StrongDual ℝ L) : fineHeightProduct a L T ρ (restrictedRoot a Y.val) P Λ =
      centralizerProduct L T ρ (expRootBase Y) P Λ := by
  rw [individual_product]
  unfold fineHeightProduct
  refine Finset.prod_congr rfl fun δ _ => ?_
  rw [expRootBase, expRootBase, height_pair hle]

private lemma active_log (hle : L ≤ a) {Y : L}
    (hY : Y ∈ regularHeights ((restrictedRoots L T).erase 0))
    (hd : δ ∈ T) (hn : restrictedRoot L δ ≠ 0) :
    ContinuousAt (fun X : a => Real.log (expRootBase X (restrictedRoot a δ)))
      (restrictedRoot a Y.val) := by
  have hc : Continuous (fun X : a => expRootBase X (restrictedRoot a δ)) := by
    unfold expRootBase
    fun_prop
  refine hc.continuousAt.log (expRootBase_ne ?_)
  rw [height_pair hle]
  exact hY _ (Finset.mem_erase.mpr ⟨hn, Finset.mem_image_of_mem _ hd⟩)

private lemma continuous_product (hle : L ≤ a) {Y : L}
    (hY : Y ∈ regularHeights ((restrictedRoots L T).erase 0)) (ρ : E → E) (P : Finset E)
    (Λ : StrongDual ℝ L) : ContinuousAt (fun X : a => fineHeightProduct a L T ρ X P Λ)
      (restrictedRoot a Y.val) := by
  unfold fineHeightProduct ContinuousAt
  refine tendsto_finsetProd _ fun δ hd => ?_
  obtain ⟨hδ, hn, _⟩ := Finset.mem_filter.mp hd
  exact (tendsto_const_nhds.mul (tendsto_const_nhds.mul
    ((Complex.continuous_ofReal.tendsto _).comp (active_log hle hY hδ hn)))).cexp

/-- Gather individual logarithms on the same ambient root. The root assignment is
fixed as the height varies, so the coefficients are continuous at the given point. -/
private lemma gather_roots (hle : L ≤ a) (hr : RootsOnAmbientRays R a T)
    (hρ : ∀ δ ∈ T, ∃ s : ℝ, ρ δ = s • δ) {Y : L}
    (hY : Y ∈ regularHeights ((restrictedRoots L T).erase 0)) :
    ∃ p : a → L → ℝ, (∀ α, ContinuousAt (fun X => p X α) (restrictedRoot a Y.val)) ∧
      ∀ X, ∀ P ∈ parabolics R L, ∀ Λ, fineHeightProduct a L T ρ X P Λ =
        correctionFamily L (fun α => p X α • α) (fun _ => Real.exp 1) P Λ := by
  let U := T.filter (fun δ => restrictedRoot L δ ≠ 0)
  have hchoices : ∀ δ ∈ U, ∃ γ : E, ∃ m : ℚ, γ ∈ R ∧ 0 < m ∧
      restrictedRoot L δ = (m : ℝ) • restrictedRoot L γ := by
    intro δ hd
    obtain ⟨hδ, hn⟩ := Finset.mem_filter.mp hd
    obtain ⟨γ, hg, m, hm, _, he⟩ := ambient_choice hle hr hδ hn
    exact ⟨γ, m, hg, hm, he⟩
  choose! v m hv using hchoices
  choose! s hs using hρ
  let w (δ : E) := restrictedRoot L (v δ)
  let p (X : a) (α : L) := ∑ δ ∈ U with w δ = α,
    s δ * (m δ : ℝ) * Real.log (expRootBase X (restrictedRoot a δ))
  refine ⟨p, ?_, ?_⟩
  · intro α
    unfold p ContinuousAt
    refine tendsto_finsetSum _ fun δ hd => ?_
    obtain ⟨hδ, hn⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
    exact tendsto_const_nhds.mul (active_log hle hY hδ hn)
  intro X P hP Λ
  have hset : centralizerPositive L T P = U.filter fun δ => w δ ∈ restrictedRoots L P := by
    ext δ
    rw [Finset.mem_filter]
    constructor
    · intro hd
      obtain ⟨hδ, hn, _⟩ := Finset.mem_filter.mp hd
      have hu : δ ∈ U := Finset.mem_filter.mpr ⟨hδ, hn⟩
      obtain ⟨hg, hm, he⟩ := hv δ hu
      exact ⟨hu, Finset.mem_image_of_mem _ ((positive_iff hP hδ hn hg hm he).mp hd)⟩
    · rintro ⟨hu, hw⟩
      obtain ⟨hδ, hn⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, hm, he⟩ := hv δ hu
      exact Finset.mem_filter.mpr ⟨hδ, hn, _, hw, _, hm, he⟩
  unfold fineHeightProduct correctionFamily
  rw [hset, ← Finset.prod_fiberwise_eq_prod_filter]
  refine Finset.prod_congr rfl fun α _ => ?_
  unfold rootCorrection
  rw [← Complex.exp_sum, Real.log_exp, map_smul, smul_eq_mul]
  simp only [p, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
  apply congrArg Complex.exp
  refine Finset.sum_congr rfl fun δ hd => ?_
  obtain ⟨hu, hw⟩ := Finset.mem_filter.mp hd
  have he : restrictedRoot L δ = (m δ : ℝ) • α :=
    (hv δ hu).2.2.trans (congrArg ((m δ : ℝ) • ·) hw)
  have heρ : restrictedRoot L (ρ δ) = s δ • ((m δ : ℝ) • α) := by
    rw [hs δ (Finset.mem_filter.mp hu).1, ← he]
    exact map_smul L.orthogonalProjectionOnto _ _
  rw [heρ, map_smul, map_smul]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_one]
  ring

private lemma value_congr {f g : Finset E → StrongDual ℝ L → ℂ}
    (h : ∀ P ∈ parabolics R L, ∀ Λ, f P Λ = g P Λ) :
    familyZeroValue R L f = familyZeroValue R L g := by
  have hc : cM R L f = cM R L g := by
    funext Λ
    exact Finset.sum_congr rfl fun P hP => congrArg (· * (theta L P Λ)⁻¹) (h P hP Λ)
  unfold familyZeroValue
  rw [hc]

private lemma continuous_value (hR : IsRootSet R) (hL : IsLeviSpace R L)
    (p : a → L → ℝ) (z : a) (hc : ∀ α, ContinuousAt (fun X => p X α) z) :
    ContinuousAt (fun X => familyZeroValue R L
      (correctionFamily L (fun α => p X α • α) (fun _ => Real.exp 1))) z := by
  unfold ContinuousAt
  simp only [Expansions.rootExpansion R L hR hL, Real.log_exp, mul_one]
  refine tendsto_finsetSum _ fun B _ => tendsto_const_nhds.mul ?_
  refine tendsto_finsetProd _ fun α _ => ?_
  exact (Complex.continuous_ofReal.tendsto _).comp ((hc α).tendsto.div_const 2)

/-- Induction of the centralizer product commutes with the height limit, at
individual spectral parameters and for the value at spectral zero. -/
theorem centralizerLimit (R : Finset E) (a L : Submodule ℝ E) (T : Finset E) (ρ : E → E) :
    CentralizerLimitStatement R a L T ρ := by
  intro hR hL hle hr hρ F
  have hi : ∀ X, ∀ P ∈ parabolics R L, F X P = fineHeightProduct a L T ρ X P :=
    fun X _ hP => induced_product hR hle hr hρ X hP
  refine ⟨hi, ?_⟩
  intro Y hY z c
  have he : ∀ P ∈ parabolics R L, ∀ Λ, F z P Λ = c P Λ := by
    intro P hP Λ
    rw [hi z P hP]
    exact at_height hle T ρ Y P Λ
  have hv := value_congr he
  refine ⟨?_, hv, ?_⟩
  · intro P hP Λ
    refine ⟨he P hP Λ, ?_⟩
    rw [← he P hP Λ]
    simp only [hi _ P hP]
    exact continuous_product hle hY ρ P Λ
  · obtain ⟨p, hc, hp⟩ := gather_roots hle hr hρ hY
    have hvp (X : a) : familyZeroValue R L (F X) = familyZeroValue R L
        (correctionFamily L (fun α => p X α • α) (fun _ => Real.exp 1)) := by
      apply value_congr
      intro P hP Λ
      rw [hi X P hP, hp X P hP]
    rw [← hv]
    simp only [hvp]
    exact continuous_value hR hL p z hc

end Langlands.Stabilization.Local.WeightedReal.LogGerms
