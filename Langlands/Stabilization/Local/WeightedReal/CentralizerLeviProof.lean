import Langlands.Stabilization.Local.WeightedReal.CentralizerLevi
import Langlands.Stabilization.Local.WeightedReal.CentralizerGermProof
import Langlands.Stabilization.Local.WeightedReal.GermLeviProof
import Langlands.LinearAlgebra.GMFamilyInducedValues

/-! # Restriction of centralizer fibres and inverse rows to a Levi -/

noncomputable section

open Classical Module Langlands.GMFamily Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R T P : Finset E} {a L K J : Submodule ℝ E} {ρ : E → E} {δ γ : E}

private lemma restrict_zero (hle : K ≤ L) (h : restrictedRoot L δ = 0) :
    restrictedRoot K δ = 0 := by
  rw [← restrictedRoot_nested hle δ, h]
  exact map_zero K.orthogonalProjectionOnto

private lemma restrict_multiple (hle : K ≤ L) {m : ℝ}
    (h : restrictedRoot L δ = m • restrictedRoot L γ) :
    restrictedRoot K δ = m • restrictedRoot K γ := by
  rw [← restrictedRoot_nested hle δ, ← restrictedRoot_nested hle γ, h]
  exact map_smul K.orthogonalProjectionOnto _ _

private lemma smaller_rays (hr : RootsOnAmbientRays R a T) (hl : L ≤ a) :
    RootsOnAmbientRays R L T := by
  intro β hb
  obtain ⟨hn, hβ⟩ := Finset.mem_erase.mp hb
  obtain ⟨δ, hd, rfl⟩ := Finset.mem_image.mp hβ
  have ha : restrictedRoot a δ ≠ 0 := fun he => hn (restrict_zero hl he)
  obtain ⟨α, hα, m, hm, he⟩ := hr _ (Finset.mem_erase.mpr ⟨ha, Finset.mem_image_of_mem _ hd⟩)
  obtain ⟨γ, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hα).2
  have he' := restrict_multiple hl he
  have hg' : restrictedRoot L γ ≠ 0 := fun hz => hn (by rw [he', hz, smul_zero])
  exact ⟨_, Finset.mem_erase.mpr ⟨hg', Finset.mem_image_of_mem _ hg⟩, m, hm, he'⟩

private lemma subsystem_rays (hr : RootsOnAmbientRays R L T) (hle : K ≤ L) :
    RootsOnAmbientRays (rootsAt R K) L (rootsAt T K) := by
  intro β hb
  obtain ⟨hn, hβ⟩ := Finset.mem_erase.mp hb
  obtain ⟨δ, hd, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨hδ, hz⟩ := Finset.mem_filter.mp hd
  obtain ⟨α, hα, m, hm, he⟩ := hr _ (Finset.mem_erase.mpr ⟨hn, Finset.mem_image_of_mem _ hδ⟩)
  obtain ⟨hαn, hαR⟩ := Finset.mem_erase.mp hα
  obtain ⟨γ, hg, rfl⟩ := Finset.mem_image.mp hαR
  have he' := restrict_multiple hle he
  rw [hz] at he'
  have hg' : restrictedRoot K γ = 0 :=
    (smul_eq_zero.mp he'.symm).resolve_left (show 0 < (m : ℝ) by exact_mod_cast hm).ne'
  have hmem : γ ∈ rootsAt R K := Finset.mem_filter.mpr ⟨hg, hg'⟩
  exact ⟨_, Finset.mem_erase.mpr ⟨hαn, Finset.mem_image_of_mem _ hmem⟩, m, hm, he⟩

private lemma selected_vanish (hK : K ≤ J) (hJ : J ≤ L)
    (hP : P ∈ parabolics (rootsAt R J) L) (hd : δ ∈ centralizerPositive L T P) :
    restrictedRoot K δ = 0 := by
  obtain ⟨_, _, α, hα, m, _, he⟩ := Finset.mem_filter.mp hd
  obtain ⟨γ, hg, rfl⟩ := Finset.mem_image.mp hα
  have hg' : γ ∈ rootsAt R J := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1 hg
  apply restrict_zero hK
  rw [restrict_multiple hJ he, (Finset.mem_filter.mp hg').2, smul_zero]

private lemma restriction_product (hK : K ≤ J) (hJ : J ≤ L) (hP : P ∈ parabolics (rootsAt R J) L)
    (T : Finset E) (ρ : E → E) (b : L → ℝ) :
    centralizerProduct L (rootsAt T K) ρ b P = centralizerProduct L T ρ b P := by
  have hset : centralizerPositive L (rootsAt T K) P = centralizerPositive L T P := by
    ext δ
    constructor
    · intro hd
      obtain ⟨ht, h⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, h⟩
    · intro hd
      obtain ⟨ht, h⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht, selected_vanish hK hJ hP hd⟩, h⟩
  funext Λ
  unfold centralizerProduct correctionFamily
  rw [hset]
  refine Finset.prod_congr rfl fun α hα => ?_
  obtain ⟨δ, hd, rfl⟩ := Finset.mem_image.mp hα
  have hz := selected_vanish hK hJ hP hd
  have hf : (rootsAt T K).filter (fun γ => restrictedRoot L γ = restrictedRoot L δ) =
      T.filter (fun γ => restrictedRoot L γ = restrictedRoot L δ) := by
    ext γ
    simp only [rootsAt, Finset.mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    rw [← restrictedRoot_nested (hK.trans hJ) γ, h.2, restrictedRoot_nested (hK.trans hJ), hz]
  unfold rootCorrection projectedRho
  rw [hf]

private lemma table_exists (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hr : ∀ L ∈ leviSpaces R a, RootsOnAmbientRays R L T)
    (hρ : ∀ δ ∈ T, ∃ s : ℝ, ρ δ = s • δ) :
    ∃ r, IsCentralizerTable R a T ρ r ∧ ∀ L ∈ leviSpaces R a, r L L = 1 := by
  have row (L) (hl : L ∈ leviSpaces R a) :
      centralizerLeviValue R a L L T ρ = 1 ∧
      ∀ J ∈ leviSpaces R a, J ≤ L → centralizerLeviValue R a L J T ρ ∈ logFunctions R a := by
    have hc := centralizerGerm R a L T hR ha hl (hr L hl)
    obtain ⟨v, m, hv⟩ := hc.1
    obtain ⟨⟨q, hq⟩, he⟩ := hc.2 ρ hρ
    obtain ⟨_, _, hd, hj⟩ := he q hq v m hv
    exact ⟨hd, fun J hJ h => (hj J hJ h).2⟩
  let r : Submodule ℝ E → Submodule ℝ E → logFunctions R a := fun L J =>
    if h : L ∈ leviSpaces R a ∧ J ∈ leviSpaces R a ∧ J ≤ L then
      ⟨_, (row L h.1).2 J h.2.1 h.2.2⟩ else 0
  have ht : IsCentralizerTable R a T ρ r := by
    intro L hl J hj h
    simp only [r, dite_eq_left (show L ∈ leviSpaces R a ∧ J ∈ leviSpaces R a ∧ J ≤ L from
      ⟨hl,hj,h⟩)]
  exact ⟨r, ht, fun L hl => Subtype.ext ((ht L hl L hl le_rfl).trans (row L hl).1)⟩

private lemma same_value (hK : K ≤ J) (hJ : J ≤ L) (T : Finset E) (ρ : E → E)
    (H : regular R a) (X : regular (rootsAt R K) a) (hx : X.val = H.val) :
    centralizerLeviValue (rootsAt R K) a L J (rootsAt T K) ρ X =
      centralizerLeviValue R a L J T ρ H := by
  have hr : rootsAt (rootsAt R K) J = rootsAt R J := by
    ext δ
    simp only [rootsAt, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, restrict_zero hK h.2⟩, h.2⟩⟩
  let b := expRootBase (L.orthogonalProjectionOnto H.val.val)
  have hc : cM (rootsAt R J) L (centralizerProduct L (rootsAt T K) ρ b) =
      cM (rootsAt R J) L (centralizerProduct L T ρ b) := by
    funext Λ
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [restriction_product hK hJ hP T ρ b]
  unfold centralizerLeviValue
  rw [hx]
  change familyZeroValue (rootsAt (rootsAt R K) J) L (centralizerProduct L (rootsAt T K) ρ b) =
    familyZeroValue (rootsAt R J) L (centralizerProduct L T ρ b)
  unfold familyZeroValue
  rw [hr, hc]

private lemma row_restrict {U : Finset E}
    {r : Submodule ℝ E → Submodule ℝ E → logFunctions R a}
    {s : Submodule ℝ E → Submodule ℝ E → logFunctions U a}
    (hi : leviSpaces U a = (leviSpaces R a).filter (K ≤ ·)) (X : regular U a) (H : regular R a)
    (he : ∀ L ∈ leviSpaces U a, ∀ J ∈ leviSpaces U a, J ≤ L → (s L J).val X = (r L J).val H)
    (J : Submodule ℝ E) (hJ : J ∈ leviSpaces U a) :
    (inverseRow U a s J).val X = (inverseRow R a r J).val H := by
  by_cases hj : J = a
  · rw [inverseRow, ite_eq_left hj, inverseRow, ite_eq_left hj]
    rfl
  have hk := (Finset.mem_filter.mp (hi ▸ hJ : J ∈ (leviSpaces R a).filter (K ≤ ·))).2
  let f : logFunctions U a →ₗ[ℂ] ℂ := (LinearMap.proj X).comp (logFunctions U a).toSubmodule.subtype
  let g : logFunctions R a →ₗ[ℂ] ℂ := (LinearMap.proj H).comp (logFunctions R a).toSubmodule.subtype
  change f (inverseRow U a s J) = g (inverseRow R a r J)
  rw [inverseRow, ite_eq_right hj, inverseRow, ite_eq_right hj, map_neg, map_neg, map_sum, map_sum,
    hi, Finset.sum_filter]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun L hl => ?_
  by_cases h : J < L
  · have hkl := hk.trans h.le
    have hL : L ∈ leviSpaces U a := by rw [hi]; exact Finset.mem_filter.mpr ⟨hl, hkl⟩
    rw [ite_eq_left hkl, dite_eq_left h, dite_eq_left h]
    change (inverseRow U a s L).val X * (s L J).val X = (inverseRow R a r L).val H * (r L J).val H
    rw [he L hL J hJ h.le, row_restrict hi X H he L hL]
  · simp only [dite_eq_right h, map_zero, ite_self]
termination_by finrank ℝ E - finrank ℝ J
decreasing_by
  have hdim := Submodule.finrank_lt_finrank_of_lt h
  have hle := Submodule.finrank_le L
  omega

private lemma compatible_rows (hR : IsRootSet R) (ha : IsLeviSpace R a) (hK : K ∈ leviSpaces R a)
    (hu : IsRootSet (rootsAt R K)) (hau : IsLeviSpace (rootsAt R K) a)
    (hc : centralSpace (rootsAt R K) = K)
    (hi : leviSpaces (rootsAt R K) a = (leviSpaces R a).filter (K ≤ ·))
    {r : Submodule ℝ E → Submodule ℝ E → logFunctions R a}
    {s : Submodule ℝ E → Submodule ℝ E → logFunctions (rootsAt R K) a}
    (hrt : IsCentralizerTable R a T ρ r)
    (hst : IsCentralizerTable (rootsAt R K) a (rootsAt T K) ρ s) :
    LeviRowCompatibility.{u,v} R (rootsAt R K) a K r s := by
  intro H Y hY
  have hm (L) (hl : L ∈ leviSpaces (rootsAt R K) a) : L ∈ leviSpaces R a ∧ K ≤ L :=
    Finset.mem_filter.mp (hi ▸ hl)
  have hsub : (rootsAt R K) ⊆ R := Finset.filter_subset _ _
  have hforms := ((germRestriction.{u,v} R a hR ha).2 (rootsAt R K) hsub hu hau).1
  let X := restrictRegular hforms H
  have hx : X.val = H.val := by unfold X restrictRegular; rfl
  have hd : (Y - X.val).val ∈ centralSpace (rootsAt R K) := by rw [hx, hc]; exact hY
  obtain ⟨hy, hy'⟩ := (germRestriction.{u,v} (rootsAt R K) a hu hau).1 X Y hd
  have he (L) (hl : L ∈ leviSpaces (rootsAt R K) a) (J) (hj : J ∈ leviSpaces (rootsAt R K) a) (h : J ≤ L) :
      (s L J).val ⟨Y, hy⟩ = (r L J).val H := by
    exact (hy' (s L J)).trans ((congrFun (hst L hl J hj h) X).trans
      ((same_value (hm J hj).2 h T ρ H X hx).trans
        (congrFun (hrt L (hm L hl).1 J (hm J hj).1 h) H).symm))
  have hi' := row_restrict hi ⟨Y, hy⟩ H he
  refine ⟨hy, hi', ?_⟩
  intro D _ _ d
  have hku : K ∈ leviSpaces (rootsAt R K) a := by rw [hi]; exact Finset.mem_filter.mpr ⟨hK, le_rfl⟩
  exact congrArg (fun c : ℂ => (expansionSign a K * c) • d) (hi' K hku)

/-- Simultaneous restriction preserves the products and the evaluation of the
inverse recursion on every common Levi interval. -/
theorem centralizerLevi (R : Finset E) (a : Submodule ℝ E) (T : Finset E) (ρ : E → E) :
    CentralizerLeviStatement.{u,v} R a T ρ := by
  intro hR ha hr hρ
  have hall (L) (hl : L ∈ leviSpaces R a) : RootsOnAmbientRays R L T :=
    smaller_rays hr ((mem_leviSpaces_iff hR ha L).mp hl).1
  refine ⟨table_exists hR ha hall hρ, ?_⟩
  intro K hK
  dsimp only
  obtain ⟨hu, hau, hc, hi, _⟩ := (germLevi.{u,v} R a hR ha (fun _ _ => 0)
    (fun _ _ => ⟨1, one_ne_zero⟩)).2 K hK
  have hm (L) (hl : L ∈ leviSpaces (rootsAt R K) a) : L ∈ leviSpaces R a ∧ K ≤ L :=
    Finset.mem_filter.mp (hi ▸ hl)
  have hrv : ∀ L ∈ leviSpaces (rootsAt R K) a, RootsOnAmbientRays (rootsAt R K) L (rootsAt T K) :=
    fun L hl => subsystem_rays (hall L (hm L hl).1) (hm L hl).2
  refine ⟨hrv, fun _ _ J hj h _ hp b => restriction_product (hm J hj).2 h hp T ρ b,
    table_exists hu hau hrv (fun δ hd => hρ δ (Finset.mem_filter.mp hd).1), ?_⟩
  exact fun _ _ hrt hst => compatible_rows hR ha hK hu hau hc hi hrt hst

end Langlands.Stabilization.Local.WeightedReal.LogGerms
