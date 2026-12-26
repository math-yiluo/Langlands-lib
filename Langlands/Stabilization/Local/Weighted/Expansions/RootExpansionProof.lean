import Langlands.Stabilization.Local.Weighted.Expansions.RootExpansion
import Langlands.Stabilization.Local.Weighted.Expansions.InversionProof
import Langlands.LinearAlgebra.GMFamilyGramCoordinates

/-! # The volume expansion by inserting one root at a time

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.3.2,
printed pp. 281–282, between formulas (4) and (5). The regular value of a product of
root factors over labelled roots satisfies the recurrence obtained by inserting one label,
derived from the product formula `CorrectionMatrix.correction_mul`; the sum of Gram volumes
satisfies the same recurrence by projecting away the inserted vector. -/

noncomputable section
open Classical Filter Langlands.GMFamily Langlands.Endoscopy.Weighted
open scoped Topology RealInnerProductSpace

namespace Langlands.Stabilization.Local.Weighted.Expansions
open CorrectionMatrix

universe u

namespace VolumeExpansion

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a L : Submodule ℝ E} {s : Finset ι} {v : ι → E} {w : ι → ℝ}

/-- Keep the labels when different roots have the same projection. -/
private def base (a : Submodule ℝ E) (v : ι → E) (w : ι → ℝ) (s : Finset ι) (α : a) : ℝ :=
  Real.exp (2 * ∑ j ∈ s, if restrictedRoot a (v j) = α then w j else 0)

private def terms (a : Submodule ℝ E) (v : ι → E) (w : ι → ℝ) (s : Finset ι) :=
  correctionFamily a id (base a v w s)

private def num (R : Finset E) (a : Submodule ℝ E) (v : ι → E) (w : ι → ℝ) (s : Finset ι) :=
  familyZeroValue R a (terms a v w s)

private theorem lines (R : Finset E) (a : Submodule ℝ E) :
    ∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ t : ℝ, id α = t • α := fun _ _ _ => ⟨1, (one_smul _ _).symm⟩

private theorem eval_terms (P : Finset E) (Λ : StrongDual ℝ a) :
    terms a v w s P Λ = ∏ j ∈ s, if restrictedRoot a (v j) ∈ restrictedRoots a P then
      Complex.exp (Complex.I * (Λ (restrictedRoot a (v j)) : ℂ) * (w j : ℂ)) else 1 := by
  let f (j : ι) (α : a) := if restrictedRoot a (v j) = α then
    Complex.exp (Complex.I * (Λ α : ℂ) * (w j : ℂ)) else 1
  trans ∏ α ∈ restrictedRoots a P, ∏ j ∈ s, f j α
  · refine Finset.prod_congr rfl fun α hα => ?_
    trans ∏ j ∈ s, Complex.exp (Complex.I * (Λ α : ℂ) *
      ((if restrictedRoot a (v j) = α then w j else 0 : ℝ) : ℂ))
    · rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum]
      simp only [rootCorrection, base, Real.log_exp, id_eq, smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
      congr 1
      ring
    · exact Finset.prod_congr rfl fun j _ => by by_cases h : restrictedRoot a (v j) = α <;> simp [f,h]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ => by simp [f, Finset.prod_ite_eq]

private theorem on_chamber {P : Finset E} (hP : P ∈ parabolics R a) {x : E} (hx : x ∈ R) :
    restrictedRoot a x ∈ restrictedRoots a P ↔ x ∈ P := by
  obtain ⟨p,hp,rfl⟩ := mem_parabolics_iff.mp hP
  refine ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
  refine Finset.mem_filter.mpr ⟨hx, ?_⟩
  rw [← inner_restrictedRoot hp.1, ← he, inner_restrictedRoot hp.1]
  exact (Finset.mem_filter.mp hy).2

private theorem chamber_terms {P : Finset E} (hP : P ∈ parabolics R a)
    (hv : ∀ j ∈ s, v j ∈ R) (Λ : StrongDual ℝ a) :
    terms a v w s P Λ = ∏ j ∈ s, if v j ∈ P then
      Complex.exp (Complex.I * (Λ (restrictedRoot a (v j)) : ℂ) * (w j : ℂ)) else 1 := by
  rw [eval_terms]
  exact Finset.prod_congr rfl fun j hj => by simp only [on_chamber hP (hv j hj)]

private theorem number_congr {c d : Finset E → StrongDual ℝ a → ℂ}
    (he : ∀ P ∈ parabolics R a, ∀ Λ, c P Λ = d P Λ) :
    familyZeroValue R a c = familyZeroValue R a d := by
  have h : cM R a c = cM R a d := by
    funext Λ
    exact Finset.sum_congr rfl fun P hP => by rw [he P hP]
  rw [familyZeroValue, familyZeroValue, h]

private theorem induced_terms (hR : IsRootSet R) (hLa : L ≤ a)
    (hv : ∀ j ∈ s, v j ∈ R) :
    familyZeroValue R L (inducedFamily R L a (terms a v w s)) = num R L v w s := by
  apply number_congr
  intro P hP Λ
  obtain ⟨Q,hQ,hPQ⟩ := exists_fine_parabolic_extension hLa hP
  have hc : IsFamily R a (terms a v w s) := isFamily_product (lines R a)
  rw [inducedFamily_eq_of_extension hR hLa hc hP hQ hPQ, chamber_terms hQ hv, chamber_terms hP hv]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hx : extendParam L a Λ (restrictedRoot a (v j)) = Λ (restrictedRoot L (v j)) :=
    congrArg Λ (restrictedRoot_nested hLa (v j))
  rw [hx]
  by_cases hz : restrictedRoot L (v j) = 0
  · simp [hz]
  have he : v j ∈ Q ↔ v j ∈ P := by
    refine ⟨fun h => ?_, fun h => hPQ h⟩
    obtain ⟨p,hp,rfl⟩ := mem_parabolics_iff.mp hP
    obtain ⟨q,hq,rfl⟩ := mem_parabolics_iff.mp hQ
    have hr := hv j hj
    refine Finset.mem_filter.mpr ⟨hr, ?_⟩
    rcases lt_or_gt_of_ne (hp.2 _ hr hz) with hn | hn
    · have hm : -(v j) ∈ posSet R p :=
        Finset.mem_filter.mpr ⟨hR.neg_mem hr, by rw [inner_neg_left]; exact neg_pos.mpr hn⟩
      have ht := (Finset.mem_filter.mp (hPQ hm)).2
      rw [inner_neg_left] at ht
      exact False.elim ((not_lt_of_ge (Finset.mem_filter.mp h).2.le) (neg_pos.mp ht))
    · exact hn
  simp only [he]

private theorem mult (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {i : ι} (hi : i ∉ s) (hv : ∀ j ∈ s, v j ∈ R) :
    num R a v w (insert i s) = ∑ L ∈ leviSpaces R a,
      leviCorrection R a L (terms a v w {i}) * num R L v w s := by
  have he : terms a v w (insert i s) = familyMul a (terms a v w {i}) (terms a v w s) := by
    funext P Λ
    simp only [familyMul, eval_terms, Finset.prod_insert hi, Finset.prod_singleton]
  unfold num
  rw [he, terms, terms, correction_mul hR ha (lines R a) (lines R a)]
  exact Finset.sum_congr rfl fun L hL => congrArg (_ * ·)
    (induced_terms hR ((mem_leviSpaces_iff hR ha L).mp hL).1 hv)

private def cut (R : Finset E) (L : Submodule ℝ E) := R.filter fun x => restrictedRoot L x = 0

private theorem cut_properties (hR : IsRootSet R) (ha : IsLeviSpace R a) (hL : L ∈ leviSpaces R a) :
    IsRootSet (cut R L) ∧ IsLeviSpace (cut R L) a ∧ centralSpace (cut R L) = L := by
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hL
  rw [cut, ← face_roots hR hQ]
  refine ⟨isRootSet_leviRoots hR hQ, isLeviSpace_leviRoots_of_mem_faces hR ha hQ, ?_⟩
  obtain ⟨q,hq,rfl⟩ := mem_faces_iff.mp hQ
  rw [faceSpace_posSet_eq hR ha hq]
  ext x
  rw [mem_centralSpace_iff, mem_leviSpaceOf_iff]
  simp only [mem_leviRoots_posSet hR, and_imp]

private theorem central_zero {x : E} (hx : x ∈ R) : restrictedRoot (centralSpace R) x = 0 :=
  (restrictedRoot_eq_zero_iff_forall_inner _ _).mpr fun _ h => mem_centralSpace_iff.mp h x hx

private theorem cut_center : cut R (centralSpace R) = R :=
  Finset.filter_true_of_mem fun _ hx => central_zero hx

private theorem num_inactive (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {i : ι} (hi : restrictedRoot a (v i) = 0) :
    num R a v w {i} = if a = centralSpace R then 1 else 0 := by
  rw [← constant_number hR ha]
  apply number_congr
  intro P _ Λ
  simp [eval_terms, hi]

private theorem cut_inactive (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hL : L ∈ leviSpaces R a) {i : ι} (h : restrictedRoot L (v i) ≠ 0) :
    num (cut R L) a v w {i} = if a = L then 1 else 0 := by
  obtain ⟨hr,hl,hz⟩ := cut_properties hR ha hL
  rw [← hz, ← constant_number hr hl, hz]
  apply number_congr
  intro P hP Λ
  have hn : restrictedRoot a (v i) ∉ restrictedRoots a P := by
    intro he
    obtain ⟨x,hx,hx'⟩ := Finset.mem_image.mp he
    obtain ⟨p,_,rfl⟩ := mem_parabolics_iff.mp hP
    have hLa := ((mem_leviSpaces_iff hR ha L).mp hL).1
    apply h
    rw [← restrictedRoot_nested hLa, ← hx', restrictedRoot_nested hLa]
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  simp [eval_terms, hn]

private theorem single_double (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {i : ι} (hi : v i ∈ R) (hn : restrictedRoot a (v i) ≠ 0) :
    (2 : ℂ) ^ (Module.finrank ℝ a - Module.finrank ℝ (centralSpace R)) * num R a v w {i} =
      2 * num R a v w {i} := by
  let c := terms a v w {i}
  have hc : IsFamily R a c := isFamily_product (lines R a)
  have hd : IsFamily R a (familyMul a c c) := by
    refine ⟨fun P hP => (hc.1 P hP).mul (hc.1 P hP), ?_⟩
    intro P hP Q hQ u hu Λ hΛ
    simp only [familyMul, hc.2 P hP Q hQ u hu Λ hΛ]
  have he : ∀ P Λ, familyMul a c c P Λ = c P ((2 : ℝ) • Λ) := by
    intro P Λ
    simp only [familyMul, c, eval_terms, Finset.prod_singleton, smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    split
    · rw [← Complex.exp_add]; congr 1; ring
    · exact one_mul _
  have hh := scale_number hR ha hc hd (s := 2) (by norm_num) he
  rw [Complex.ofReal_ofNat] at hh
  change _ * familyZeroValue R a c = _
  rw [← hh, show c = correctionFamily a id (base a v w {i}) from rfl,
    correction_mul hR ha (lines R a) (lines R a)]
  have hz : a ≠ centralSpace R := fun h => hn (by rw [h]; exact central_zero hi)
  trans ∑ L ∈ leviSpaces R a,
    ((if a = L then num R a v w {i} else 0) + (if L = centralSpace R then num R a v w {i} else 0))
  · refine Finset.sum_congr rfl fun L hL => ?_
    obtain ⟨hLa,hL'⟩ := (mem_leviSpaces_iff hR ha L).mp hL
    have hv : ∀ j ∈ ({i} : Finset ι), v j ∈ R := by simpa
    change num (cut R L) a v w {i} * familyZeroValue R L (inducedFamily R L a c) = _
    rw [induced_terms hR hLa hv]
    by_cases h : restrictedRoot L (v i) = 0
    · have hne : a ≠ L := fun e => hn (by rwa [e])
      rw [num_inactive hR hL' h, ite_eq_right hne, zero_add]
      split
      · subst L; rw [cut_center, mul_one]
      · rw [mul_zero]
    · have hne : L ≠ centralSpace R := fun e => h (by rw [e]; exact central_zero hi)
      rw [cut_inactive hR ha hL h, ite_eq_right hne, add_zero]
      split
      · subst L; rw [one_mul]
      · rw [zero_mul]
  rw [Finset.sum_add_distrib]
  simp [self_mem_leviSpaces hR ha, centralSpace_mem_leviSpaces hR ha, two_mul]

private theorem rank_one_chamber (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {x : E} (hx : x ∈ R) (hn : restrictedRoot a x ≠ 0)
    (hr : Module.finrank ℝ a - Module.finrank ℝ (centralSpace R) = 1) :
    ∃ P ∈ parabolics R a, x ∈ P ∧ (∀ Q ∈ parabolics R a, x ∈ Q → Q = P) ∧
      ∀ Λ, theta a P Λ =
        (‖restrictedRoot a x‖ : ℂ)⁻¹ * (Complex.I * (Λ (restrictedRoot a x) : ℂ)) := by
  let X := restrictedRoot a x
  have hm (y : E) (hy : y ∈ R) :
      (restrictedRoot a y : E) ∈ a ⊓ (centralSpace R)ᗮ :=
    ⟨(restrictedRoot a y).prop, restrictedRoot_mem_orthogonal_centralSpace
      (GMFamily.centralSpace_le_of_isLeviSpace ha) hy⟩
  have hr' : Module.finrank ℝ ↥(a ⊓ (centralSpace R)ᗮ) = 1 := by
    have h := Submodule.finrank_add_inf_finrank_orthogonal
      (GMFamily.centralSpace_le_of_isLeviSpace ha)
    rw [inf_comm] at h
    omega
  have hline (y : E) (hy : y ∈ R) : ∃ c : ℝ, c • X = restrictedRoot a y := by
    let X' : ↥(a ⊓ (centralSpace R)ᗮ) := ⟨X, hm x hx⟩
    let inc : ↥(a ⊓ (centralSpace R)ᗮ) → E := Subtype.val
    have hn' : X' ≠ 0 := fun h => hn (Subtype.ext (congrArg inc h))
    obtain ⟨c, he⟩ := (finrank_eq_one_iff_of_nonzero' X' hn').mp hr' ⟨_, hm y hy⟩
    exact ⟨c, Subtype.ext (congrArg inc he)⟩
  have hpair {y p : E} {c : ℝ} (he : c • X = restrictedRoot a y) (hp : p ∈ a) :
      ⟪y, p⟫ = c * ⟪(X : E), p⟫ := by
    rw [← inner_restrictedRoot hp, ← he, Submodule.coe_smul_of_tower, real_inner_smul_left]
  have hpos : 0 < ⟪(X : E), (X : E)⟫ :=
    real_inner_self_pos.mpr (fun h => hn (Subtype.ext h))
  have hreg : IsRegular R a X := by
    refine ⟨X.prop, fun y hy hy' => ?_⟩
    obtain ⟨c, he⟩ := hline y hy
    rw [hpair he X.prop]
    exact mul_ne_zero (fun h => hy' (by rw [← he, h, zero_smul])) hpos.ne'
  let P := posSet R X
  have hP : P ∈ parabolics R a := mem_parabolics_iff.mpr ⟨_, hreg, rfl⟩
  refine ⟨P, hP, Finset.mem_filter.mpr ⟨hx, ?_⟩, ?_, ?_⟩
  · rwa [← inner_restrictedRoot X.prop]
  · intro Q hQ hxQ
    obtain ⟨p, hp, rfl⟩ := mem_parabolics_iff.mp hQ
    have hxp : 0 < ⟪(X : E), p⟫ := by
      rw [show X = restrictedRoot a x from rfl, inner_restrictedRoot hp.1]
      exact (Finset.mem_filter.mp hxQ).2
    ext y
    simp only [P, posSet, Finset.mem_filter]
    refine and_congr_right fun hy => ?_
    obtain ⟨c, he⟩ := hline y hy
    rw [hpair he hp.1, hpair he X.prop, mul_pos_iff_of_pos_right hxp,
      mul_pos_iff_of_pos_right hpos]
  · intro Λ
    obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp ((rank_eq hR ha hP).trans hr)
    let _ := u
    obtain ⟨y, hy, hye⟩ := exists_root_of_mem_simpleRoots (default : simpleRoots a P)
    obtain ⟨c, he⟩ := hline y (Finset.mem_filter.mp hy).1
    have hc : 0 < c := by
      have h : 0 < ⟪y, (X : E)⟫ := (Finset.mem_filter.mp hy).2
      rwa [hpair he X.prop, mul_pos_iff_of_pos_right hpos] at h
    have he' : (fun b : simpleRoots a P => (b : a)) = fun _ => c • X := by
      funext b
      rw [Subsingleton.elim b default, he, hye]
    unfold theta
    rw [he', thetaOf_smul a (fun _ : simpleRoots a P => X) (fun _ => c) (fun _ => hc)]
    simp only [thetaOf, gramVolume, Matrix.det_unique, Matrix.of_apply, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _), Fintype.prod_unique]
    rfl

private theorem exp_limit (w : ℂ) :
    Tendsto (fun z : ℂ => z⁻¹ * (Complex.exp (z * w) - 1)) (𝓝[≠] 0) (𝓝 w) := by
  have hd : HasDerivAt (fun z : ℂ => Complex.exp (z * w)) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const w).cexp
  simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd

private theorem single_one (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {i : ι} (hi : v i ∈ R) (hn : restrictedRoot a (v i) ≠ 0)
    (hr : Module.finrank ℝ a - Module.finrank ℝ (centralSpace R) = 1) :
    num R a v w {i} = (‖restrictedRoot a (v i)‖ : ℂ) * (w i : ℂ) := by
  obtain ⟨P,hP,hx,hu,ht⟩ := rank_one_chamber hR ha hi hn hr
  let X := restrictedRoot a (v i)
  let z (Λ : StrongDual ℝ a) := Complex.I * (Λ X : ℂ)
  let l := 𝓝[weightRegular R a] (0 : StrongDual ℝ a)
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular hR ha 0)
  have hz : Tendsto z l (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous z := by unfold z; fun_prop
      have h := hc.tendsto (0 : StrongDual ℝ a)
      rw [show z 0 = 0 by simp [z]] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Λ hΛ
      change z Λ ≠ 0
      intro he
      apply hΛ P hP
      rw [ht]
      exact mul_eq_zero_of_right _ he
  let c := terms a v w {i}
  have hc : IsFamily R a c := isFamily_product (lines R a)
  have hd : IsFamily R a (fun _ _ => 1) := ⟨fun _ _ => contDiff_const,
    fun _ _ _ _ _ _ _ _ => rfl⟩
  have hlim := (regular_limit hR ha hc).sub (regular_limit hR ha hd)
  have hne : a ≠ centralSpace R := by
    intro he
    rw [he, Nat.sub_self] at hr
    contradiction
  rw [constant_number hR ha, ite_eq_right hne, sub_zero] at hlim
  refine tendsto_nhds_unique hlim
    ((((exp_limit (w i)).comp hz).const_mul (‖X‖ : ℂ)).congr fun Λ => ?_)
  change (‖X‖ : ℂ) * ((z Λ)⁻¹ * (Complex.exp (z Λ * w i) - 1)) =
    cM R a c Λ - cM R a (fun _ _ => 1) Λ
  have hv : ∀ j ∈ ({i} : Finset ι), v j ∈ R := by simpa
  rw [cM, cM, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem P hP]
  · rw [show c P Λ = Complex.exp (z Λ * w i) by
          simp only [c, chamber_terms hP hv, Finset.prod_singleton, ite_eq_left hx, z, X],
        ht, mul_inv_rev (‖X‖ : ℂ)⁻¹ (z Λ), inv_inv]
    change _ = Complex.exp (z Λ * w i) * ((z Λ)⁻¹ * (‖X‖ : ℂ)) -
      1 * ((z Λ)⁻¹ * (‖X‖ : ℂ))
    ring
  · intro Q hQ hne'
    have h : v i ∉ Q := fun he => hne' (hu Q hQ he)
    simp only [c, chamber_terms hQ hv, Finset.prod_singleton, ite_eq_right h, sub_self]

open Submodule

private def wall (a : Submodule ℝ E) (x : E) : Submodule ℝ E :=
  a ⊓ (ℝ ∙ (restrictedRoot a x : E))ᗮ

private theorem mem_wall {x y : E} : y ∈ wall a x ↔ y ∈ a ∧ ⟪x,y⟫ = 0 := by
  rw [wall, Submodule.mem_inf, mem_orthogonal_singleton_iff_inner_right]
  exact and_congr_right fun hy => by rw [inner_restrictedRoot hy]

private theorem wall_levi (ha : IsLeviSpace R a) {x : E} (hx : x ∈ R) :
    IsLeviSpace R (wall a x) := by
  obtain ⟨p,hp⟩ := exists_regular_point R (wall a x)
  obtain ⟨hpa,hpx⟩ := mem_wall.mp hp.1
  refine ⟨p, le_antisymm ?_ ?_⟩
  · intro y hy
    refine mem_leviSpaceOf_iff.mpr fun z hz hzp => ?_
    have hz' : restrictedRoot (wall a x) z = 0 := by
      by_contra hn
      exact hp.2 z hz hn hzp
    exact (restrictedRoot_eq_zero_iff_forall_inner _ _).mp hz' _ hy
  · intro y hy
    exact mem_wall.mpr ⟨leviSpaceOf_le_of_mem ha hpa hy, mem_leviSpaceOf_iff.mp hy x hx hpx⟩

private theorem wall_dim {x : E} (hn : restrictedRoot a x ≠ 0) :
    Module.finrank ℝ (wall a x) + 1 = Module.finrank ℝ a := by
  have h : ℝ ∙ (restrictedRoot a x : E) ≤ a :=
    (span_singleton_le_iff_mem _ _).mpr (restrictedRoot a x).prop
  have h' := Submodule.finrank_add_inf_finrank_orthogonal h
  have hx : (restrictedRoot a x : E) ≠ 0 := fun he => hn (Subtype.ext he)
  rw [inf_comm, finrank_span_singleton hx, add_comm] at h'
  exact h'

private theorem single_other (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {i : ι} (hi : v i ∈ R) (hn : restrictedRoot a (v i) ≠ 0)
    (hr : Module.finrank ℝ a - Module.finrank ℝ (centralSpace R) ≠ 1) :
    num R a v w {i} = 0 := by
  by_contra h
  have he := mul_right_cancel₀ h (single_double hR ha hi hn)
  have he' : (2 : ℕ) ^ (Module.finrank ℝ a - Module.finrank ℝ (centralSpace R)) = 2 := by
    exact_mod_cast he
  exact hr ((pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide)).injective (by simpa using he'))

private theorem insertion (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {i : ι} (hi : i ∉ s) (hv : ∀ j ∈ s, v j ∈ R) (hx : v i ∈ R)
    (hn : restrictedRoot a (v i) ≠ 0) :
    num R a v w (insert i s) = num R a v w s +
      (‖restrictedRoot a (v i)‖ : ℂ) * (w i : ℂ) * num R (wall a (v i)) v w s := by
  let H := wall a (v i)
  have hH : H ∈ leviSpaces R a :=
    (mem_leviSpaces_iff hR ha H).mpr ⟨inf_le_left, wall_levi ha hx⟩
  have hdim := wall_dim hn
  have hzero : restrictedRoot H (v i) = 0 :=
    (restrictedRoot_eq_zero_iff_forall_inner _ _).mpr fun _ h => (mem_wall.mp h).2
  rw [mult hR ha hi hv]
  trans ∑ L ∈ leviSpaces R a,
    ((if a = L then num R a v w s else 0) + (if L = H then
      (‖restrictedRoot a (v i)‖ : ℂ) * (w i : ℂ) * num R H v w s else 0))
  · refine Finset.sum_congr rfl fun L hL => ?_
    change num (cut R L) a v w {i} * num R L v w s = _
    by_cases hz : restrictedRoot L (v i) = 0
    · have hne : a ≠ L := fun e => hn (by rwa [e])
      rw [ite_eq_right hne, zero_add]
      obtain ⟨hr,hl,hz'⟩ := cut_properties hR ha hL
      have hmem : v i ∈ cut R L := Finset.mem_filter.mpr ⟨hx,hz⟩
      split
      · next he =>
          subst L
          rw [single_one hr hl hmem hn]
          rw [hz']
          unfold H
          omega
      · next hne' =>
          have hle : L ≤ H := fun y hy => mem_wall.mpr
            ⟨((mem_leviSpaces_iff hR ha L).mp hL).1 hy,
              (restrictedRoot_eq_zero_iff_forall_inner _ _).mp hz _ hy⟩
          have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne')
          rw [single_other hr hl hmem hn, zero_mul]
          rw [hz']
          unfold H at hlt
          omega
    · have hne : L ≠ H := fun e => hz (by rwa [e])
      rw [cut_inactive hR ha hL hz, ite_eq_right hne, add_zero]
      split
      · subst L; rw [one_mul]
      · rw [zero_mul]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_eq_left hH,
    ite_eq_left (self_mem_leviSpaces hR ha)]
  rfl

private theorem insert_zero {i : ι} (hi : i ∉ s) (hn : restrictedRoot a (v i) = 0) :
    num R a v w (insert i s) = num R a v w s := by
  apply number_congr
  intro P _ Λ
  simp [eval_terms, Finset.prod_insert hi, hn]

private theorem wall_projection (a : Submodule ℝ E) (x y : E) :
    (restrictedRoot a y : E) -
      (ℝ ∙ (restrictedRoot a x : E)).starProjection (restrictedRoot a y : E) =
        (restrictedRoot (wall a x) y : E) := by
  let U := ℝ ∙ (restrictedRoot a x : E)
  let Y : E := restrictedRoot a y
  have hu : U ≤ a := (span_singleton_le_iff_mem _ _).mpr (restrictedRoot a x).prop
  have hY : Y - U.starProjection Y ∈ wall a x :=
    ⟨a.sub_mem (restrictedRoot a y).prop (hu (U.orthogonalProjectionOnto Y).prop),
      U.sub_starProjection_mem_orthogonal Y⟩
  have hproj : (wall a x).starProjection Y = Y - U.starProjection Y := by
    apply eq_starProjection_of_mem_orthogonal hY
    rw [sub_sub_cancel]
    exact (orthogonal_le (show wall a x ≤ Uᗮ from inf_le_right))
      (U.le_orthogonal_orthogonal (U.orthogonalProjectionOnto Y).prop)
  rw [← hproj]
  exact congrArg Subtype.val
    (orthogonalProjectionOnto_starProjection_of_le (show wall a x ≤ a from inf_le_left) y)

private def vol (a : Submodule ℝ E) (v : ι → E) (B : Finset ι) :=
  gramVolume fun j : B => (restrictedRoot a (v j) : E)

private theorem vol_insert {i : ι} (hi : i ∉ s) (hn : restrictedRoot a (v i) ≠ 0) :
    vol a v (insert i s) = ‖restrictedRoot a (v i)‖ * vol (wall a (v i)) v s := by
  let X : E := restrictedRoot a (v i)
  let W (j : s) : E := restrictedRoot a (v j)
  let e : PUnit.{1} ⊕ ↥s ≃ ↥(insert i s) :=
    (Equiv.sumComm _ _).trans ((Equiv.optionEquivSumPUnit _).symm.trans
      (Finset.subtypeInsertEquivOption hi).symm)
  have he : (fun j : ↥(insert i s) => (restrictedRoot a (v j) : E)) ∘ e =
      Sum.elim (fun _ => X) W := by
    funext j
    cases j <;> rfl
  have hn' : X ≠ 0 := fun h => hn (Subtype.ext h)
  have hdim : Fintype.card PUnit = Module.finrank ℝ ↥(ℝ ∙ X) := by
    simp [finrank_span_singleton hn']
  have hvol : gramVolume (fun _ : PUnit => X) = ‖restrictedRoot a (v i)‖ := by
    simp only [gramVolume, Matrix.det_unique, Matrix.of_apply, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
    rfl
  unfold vol
  rw [← gramVolume_reindex e, he, gramVolume_sumElim_sub_starProjection (ℝ ∙ X)
    _ (fun _ => mem_span_singleton_self _) (linearIndependent_unique_iff.mpr hn') hdim, hvol]
  exact congrArg (‖restrictedRoot a (v i)‖ * ·)
    (congrArg gramVolume (funext fun j : s => wall_projection a (v i) (v j)))

private def summand (a : Submodule ℝ E) (v : ι → E) (w : ι → ℝ) (B : Finset ι) : ℂ :=
  (vol a v B : ℂ) * ∏ j ∈ B, (w j : ℂ)

private theorem sum_insert_zero {i : ι} (hn : restrictedRoot a (v i) = 0) (n : ℕ) :
    ∑ B ∈ (insert i s).powersetCard n, summand a v w B =
      ∑ B ∈ s.powersetCard n, summand a v w B := by
  symm
  apply Finset.sum_subset
  · intro B hB
    obtain ⟨h,he⟩ := Finset.mem_powersetCard.mp hB
    exact Finset.mem_powersetCard.mpr ⟨h.trans (Finset.subset_insert _ _), he⟩
  · intro B hB hB'
    obtain ⟨h,he⟩ := Finset.mem_powersetCard.mp hB
    have hi : i ∈ B := by
      by_contra hnot
      exact hB' (Finset.mem_powersetCard.mpr ⟨fun j hj =>
        (Finset.mem_insert.mp (h hj)).resolve_left (fun e => hnot (e ▸ hj)), he⟩)
    have hvol : vol a v B = 0 := by
      by_contra hv
      exact ((gramVolume_ne_zero_iff _).mp hv).ne_zero ⟨i, hi⟩ (by simp [hn])
    simp [summand,hvol]

private theorem sum_insert {i : ι} (hi : i ∉ s) (hn : restrictedRoot a (v i) ≠ 0) (n : ℕ) :
    ∑ B ∈ (insert i s).powersetCard (n + 1), summand a v w B =
      ∑ B ∈ s.powersetCard (n + 1), summand a v w B +
        (‖restrictedRoot a (v i)‖ : ℂ) * (w i : ℂ) *
          ∑ B ∈ s.powersetCard n, summand (wall a (v i)) v w B := by
  have hnot (m : ℕ) {B : Finset ι} (hB : B ∈ s.powersetCard m) : i ∉ B :=
    fun h => hi ((Finset.mem_powersetCard.mp hB).1 h)
  have hd : Disjoint (s.powersetCard (n+1)) ((s.powersetCard n).image (insert i)) := by
    refine Finset.disjoint_left.mpr fun B hB he => ?_
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp he
    exact hnot _ hB (Finset.mem_insert_self _ _)
  rw [Finset.powersetCard_succ_insert hi, Finset.sum_union hd, Finset.sum_image, Finset.mul_sum]
  · apply congrArg (_ + ·)
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [summand, vol_insert (hnot _ hB) hn, Complex.ofReal_mul, Finset.prod_insert (hnot _ hB),
      summand]
    ring
  · intro A hA B hB he
    have he' := congrArg (fun B : Finset ι => B.erase i) he
    simpa only [Finset.erase_insert (hnot n hA), Finset.erase_insert (hnot n hB)] using he'

private theorem expansion (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hv : ∀ j ∈ s, v j ∈ R) :
    num R a v w s = ∑ B ∈ s.powersetCard (Module.finrank ℝ a -
      Module.finrank ℝ (centralSpace R)), summand a v w B := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have he : num R a v w ∅ = if a = centralSpace R then 1 else 0 := by
      rw [← constant_number hR ha]
      apply number_congr
      intro P _ Λ
      simp [eval_terms]
    rw [he]
    split
    · next h =>
        rw [h, Nat.sub_self, Finset.powersetCard_zero, Finset.sum_singleton]
        simp [summand, vol, gramVolume]
    · next h =>
        have hlt := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne (GMFamily.centralSpace_le_of_isLeviSpace ha) (Ne.symm h))
        rw [Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_empty]; omega),
          Finset.sum_empty]
  | @insert i s hi ih =>
    have hx := hv i (Finset.mem_insert_self _ _)
    have hv' : ∀ j ∈ s, v j ∈ R := fun j hj => hv j (Finset.mem_insert_of_mem hj)
    by_cases hn : restrictedRoot a (v i) = 0
    · rw [insert_zero hi hn, sum_insert_zero hn, ih ha hv']
    have hH := wall_levi ha hx
    have hdim := wall_dim hn
    have hle := Submodule.finrank_mono (GMFamily.centralSpace_le_of_isLeviSpace hH)
    have hr : Module.finrank ℝ a - Module.finrank ℝ (centralSpace R) =
        (Module.finrank ℝ (wall a (v i)) - Module.finrank ℝ (centralSpace R)) + 1 := by omega
    rw [insertion hR ha hi hv' hx hn, ih ha hv', ih hH hv', hr, sum_insert hi hn]

private theorem specialize (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (q b : a → ℝ) (T : Finset a) (hT : T = (restrictedRoots a R).erase 0)
    (u : a → E) (hu : ∀ α ∈ T, u α ∈ R ∧ restrictedRoot a (u α) = α) :
    familyZeroValue R a (correctionFamily a (fun α => q α • α) b) =
      ∑ B ∈ T.powersetCard (Module.finrank ℝ a - Module.finrank ℝ (centralSpace R)),
        (gramVolume (fun α : B => (α : a)) : ℂ) * ∏ α ∈ B, ((q α * Real.log (b α) / 2 : ℝ) : ℂ) := by
  let W (α : a) := q α * Real.log (b α) / 2
  trans num R a u W T
  · apply number_congr
    intro P hP Λ
    have hsub : restrictedRoots a P ⊆ T := by
      obtain ⟨p,hp,rfl⟩ := mem_parabolics_iff.mp hP
      intro α hα
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hα
      obtain ⟨hx',hxpos⟩ := Finset.mem_filter.mp hx
      rw [hT]
      exact Finset.mem_erase.mpr ⟨fun he =>
        hxpos.ne' ((restrictedRoot_eq_zero_iff_forall_inner _ _).mp he p hp.1),
        Finset.mem_image_of_mem _ hx'⟩
    rw [eval_terms, correctionFamily]
    trans ∏ α ∈ T, if α ∈ restrictedRoots a P then
      rootCorrection a (fun α => q α • α) b α ((2 : ℝ)⁻¹ • Λ) else 1
    · rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    refine Finset.prod_congr rfl fun α hα => ?_
    rw [(hu α hα).2]
    split
    · simp only [rootCorrection, smul_apply, map_smul, smul_eq_mul, W, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_div]
      congr 1
      ring
    · rfl
  rw [expansion hR ha (fun α hα => (hu α hα).1)]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hfun : (fun α : B => restrictedRoot a (u α)) = fun α : B => (α : a) :=
    funext fun α : B => (hu _ ((Finset.mem_powersetCard.mp hB).1 α.prop)).2
  rw [summand, vol, gramVolume_subtype a (fun α : B => restrictedRoot a (u α)), hfun]

end VolumeExpansion

/-- MW II.3.2, counting both signs of the nonzero restricted roots. -/
theorem rootExpansion : RootExpansionStatement.{u} := by
  intro E _ _ _ R a hR ha q b
  let T := (restrictedRoots a R).erase 0
  have hl (α : a) (hα : α ∈ T) : ∃ x ∈ R, restrictedRoot a x = α :=
    Finset.mem_image.mp (Finset.mem_erase.mp hα).2
  choose! u hu using hl
  exact VolumeExpansion.specialize hR ha q b T rfl u hu

end Langlands.Stabilization.Local.Weighted.Expansions
