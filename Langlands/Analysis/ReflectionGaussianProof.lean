import Langlands.Analysis.ReflectionGaussian
import Langlands.Analysis.LineDerivWordCalculus

/-! # The Gaussian derivative identity for a finite reflection arrangement -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Polynomial

namespace Langlands.Analysis

universe u

namespace ReflectionGaussian

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : LinearMap.BilinForm ℝ E}

/-- Polynomial expressions of degree strictly below the index, built from the forms `B w`. -/
private inductive Below (B : LinearMap.BilinForm ℝ E) : ℕ → (E → ℂ) → Prop where
  | zero {n} : Below B n (fun _ => 0)
  | const {n} (c : ℂ) : Below B (n + 1) (fun _ => c)
  | add {n f g} : Below B n f → Below B n g → Below B n (fun x => f x + g x)
  | scale {n f} (c : ℂ) : Below B n f → Below B n (fun x => c * f x)
  | lin {n f} (w : E) : Below B n f → Below B (n + 1) (fun x => (B w x : ℂ) * f x)

private theorem Below.raise {n : ℕ} {f : E → ℂ} (h : Below B n f) : Below B (n + 1) f := by
  induction h with
  | zero => exact .zero
  | const c => exact .const c
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | scale c _ ih => exact .scale c ih
  | lin w _ ih => exact .lin w ih

private theorem Below.diff {n : ℕ} {f : E → ℂ} (h : Below B n f) (v : E) :
    ∃ g, Below B n g ∧ ∀ x : E, HasDerivAt (fun t : ℝ => f (x + t • v)) (g x) 0 := by
  induction h with
  | zero => exact ⟨_, .zero, fun _ => hasDerivAt_const _ _⟩
  | const c => exact ⟨_, .zero, fun _ => hasDerivAt_const _ _⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨g, hg, hd⟩ := ih₁
    obtain ⟨k, hk, he⟩ := ih₂
    exact ⟨_, .add hg hk, fun x => (hd x).add (he x)⟩
  | scale c _ ih =>
    obtain ⟨g, hg, hd⟩ := ih
    exact ⟨_, .scale c hg, fun x => (hd x).const_mul c⟩
  | lin w hf ih =>
    obtain ⟨g, hg, hd⟩ := ih
    refine ⟨_, .add (.scale (B w v) hf.raise) (.lin w hg), fun x => ?_⟩
    have hb : HasDerivAt (fun t : ℝ => B w (x + t • v)) (B w v) 0 := by
      simpa [map_add, map_smul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (B w v)).const_add (B w x)
    simpa only [zero_smul, add_zero] using! hb.ofReal_comp.mul (hd x)

private theorem degScale (c : ℂ) (p : ℂ[X]) : (C c * p).degree ≤ p.degree :=
  (degree_mul_le ..).trans ((add_le_add_left degree_C_le _).trans (zero_add _).le)

private theorem Below.restrictLine {n : ℕ} {f : E → ℂ} (h : Below B n f) (x y : E) :
    ∃ p : ℂ[X], p.degree < n ∧ ∀ t : ℝ, p.eval (t : ℂ) = f (x + t • y) := by
  induction h with
  | zero => exact ⟨0, by simp, by simp⟩
  | const c => exact ⟨C c, degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos _), by simp⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨p, hp, he⟩ := ih₁
    obtain ⟨q, hq, hf⟩ := ih₂
    exact ⟨p + q, (degree_add_le ..).trans_lt (max_lt hp hq), by simp [he, hf]⟩
  | scale c _ ih =>
    obtain ⟨p, hp, he⟩ := ih
    exact ⟨C c * p, (degScale ..).trans_lt hp, by simp [he]⟩
  | lin w _ ih =>
    obtain ⟨p, hp, he⟩ := ih
    let q : ℂ[X] := C (B w x : ℂ) + C (B w y : ℂ) * X
    have hq : q.degree ≤ 1 := (degree_add_le ..).trans (max_le
      (degree_C_le.trans zero_le_one) ((degScale ..).trans degree_X.le))
    refine ⟨q * p, ?_, fun t => ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, add_comm _ (1 : WithBot ℕ)]
      exact (degree_mul_le ..).trans_lt ((add_le_add_left hq _).trans_lt
        (WithBot.add_lt_add_left (by simp) hp))
    · simp only [q, eval_add, eval_mul, eval_C, eval_X, he, map_add, map_smul, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_mul]
      ring

private theorem gaussian_diff (z : ℂ) (v x : E) :
    HasDerivAt (fun t : ℝ => Complex.exp (z * (B (x + t • v) (x + t • v) : ℂ)))
      (Complex.exp (z * (B x x : ℂ)) * (z * ↑(B v x + B x v))) 0 := by
  have h : HasDerivAt (fun t : ℝ => B (x + t • v) (x + t • v)) (B v x + B x v) 0 := by
    have d := hasDerivAt_id' (0 : ℝ)
    convert (((d.mul_const (B v x)).const_add (B x x)).add
      (d.mul ((d.mul_const (B v v)).const_add (B x v)))) using 1
    · ext t
      simp [map_add, map_smul]
    · simp
  simpa using (h.ofReal_comp.const_mul z).cexp

private theorem prodBelow (B : LinearMap.BilinForm ℝ E) (L : List E) :
    Below B (L.length + 1) (fun x => (L.map fun w => (B w x : ℂ)).prod) := by
  induction L with
  | nil => exact .const 1
  | cons w L ih => exact .lin w ih

/-- Separate the term obtained by differentiating the exponential at every step. -/
private theorem expansion (hs : B.IsSymm) (z : ℂ) (L : List E) :
    ∃ r, Below B L.length r ∧
      lineDerivWord L (fun x => Complex.exp (z * (B x x : ℂ))) = fun x =>
        ((2 * z) ^ L.length * (L.map fun w => (B w x : ℂ)).prod + r x) *
          Complex.exp (z * (B x x : ℂ)) := by
  induction L with
  | nil => exact ⟨_, .zero, by simp⟩
  | cons v L ih =>
    obtain ⟨r, hr, h⟩ := ih
    obtain ⟨g, hg, hd⟩ := (Below.add (.scale ((2 * z) ^ L.length) (prodBelow B L)) hr.raise).diff v
    refine ⟨_, .add hg (.scale (2 * z) (.lin v hr)), ?_⟩
    funext x
    rw [lineDerivWord_cons, h]
    refine ((hd x).mul (gaussian_diff (B := B) z v x)).deriv.trans ?_
    simp only [zero_smul, add_zero, List.length_cons, List.map_cons, List.prod_cons,
      pow_succ, hs.eq x v, Complex.ofReal_add]
    ring

private theorem word_scale (f : E → ℂ) (c : E → ℝ) (L : List E) :
    lineDerivWord (L.map fun w => c w • w) f = (L.map c).prod • lineDerivWord L f := by
  induction L with
  | nil => simp
  | cons v L ih =>
    funext x
    rw [List.map_cons, List.map_cons, List.prod_cons, Pi.smul_apply, mul_smul]
    change lineDeriv ℝ (lineDerivWord (L.map fun w => c w • w) f) x (c v • v) = _
    rw [lineDeriv_smul, ih]
    exact congrArg (c v • ·) (deriv_const_smul_field (L.map c).prod
      (fun t : ℝ => lineDerivWord L f (x + t • v)))

variable [FiniteDimensional ℝ E]

private theorem gaussian_smooth (B : LinearMap.BilinForm ℝ E) (z : ℂ) :
    ContDiff ℝ ∞ (fun x => Complex.exp (z * (B x x : ℂ))) := by
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (B.toContinuousBilinearMap.contDiff.clm_apply contDiff_id))).cexp

/-- At a point on exactly one wall, weight every other normal by its pairing with the point.
The reflection permutes these weighted vectors and negates the remaining normal. -/
private theorem wall (hs : B.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < B v v)
    {L : List E} (hL : IsReflectionList B L) (z : ℂ) {p v : E}
    (hv : v ∈ L) (hvp : B v p = 0) (hreg : ∀ w ∈ L, w ≠ v → B w p ≠ 0) :
    lineDerivWord L (fun x => Complex.exp (z * (B x x : ℂ))) p = 0 := by
  classical
  have hpos := (hp v (hL.2.1 v hv)).ne'
  let S : E →ₗ[ℝ] E := LinearMap.id - (2 / B v v) • (B v).smulRight v
  have hS (w : E) : S w = w - (2 / B v v * B w v) • v := by
    simp [S, smul_smul, hs.eq v w]
  have hvS : S v = -v := by
    rw [hS, div_mul_cancel₀ _ hpos, two_smul]
    abel
  have hpS : S p = p := by simp [hS, hs.eq p v, hvp]
  have hSq (w : E) : B (S w) (S w) = B w w := by
    rw [hS]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hs.eq v w]
    field_simp
    ring
  have hinj : Function.Injective S := by
    intro a b hab
    by_contra h
    have h' := hp (a - b) (sub_ne_zero.mpr h)
    rw [← hSq, map_sub, hab, sub_self] at h'
    simp at h'
  let c : E → ℝ := fun w => B w p
  let M := L.erase v
  let N := M.map fun w => c w • w
  have hm (w : E) : w ∈ M ↔ w ≠ v ∧ w ∈ L := hL.1.mem_erase_iff
  have hne (w : E) (hw : w ∈ M) : c w ≠ 0 := hreg w ((hm w).mp hw).2 ((hm w).mp hw).1
  have hn : N.Nodup := by
    apply List.Nodup.map_on _ (hL.1.erase v)
    intro a ha b hb e
    refine hL.2.2.1 b ((hm b).mp hb).2 a ((hm a).mp ha).2 ((c a)⁻¹ * c b) ?_
    rw [mul_smul, ← e, inv_smul_smul₀ (hne a ha)]
  have perm : (N.map S).Perm N := by
    refine ((hn.map hinj).subperm ?_).perm_of_length_le (by simp)
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
    have hcw : c (S w) = c w := by simp [c, hS, map_sub, map_smul, hvp]
    have he : c (S w) ≠ 0 := hcw.symm ▸ hne w hw
    have hmem : S w ∈ L ∨ -(S w) ∈ L := by
      rw [hS]
      exact hL.2.2.2 v hv w ((hm w).mp hw).2
    rw [map_smul]
    apply List.mem_map.mpr
    rcases hmem with h | h
    · exact ⟨S w, (hm _).mpr ⟨fun e => he (by rw [e]; exact hvp), h⟩, by rw [hcw]⟩
    · have hneg : c (-S w) = -c w := by simp [c, hS, map_sub, map_smul, hvp]
      refine ⟨-S w, (hm _).mpr ⟨?_, h⟩, by rw [hneg, neg_smul, smul_neg, neg_neg]⟩
      intro e
      exact hne w hw (neg_eq_zero.mp (hneg.symm.trans (by rw [e]; exact hvp)))
  let f : E → ℂ := fun x => Complex.exp (z * (B x x : ℂ))
  have hf : ContDiff ℝ ∞ f := gaussian_smooth B z
  have hi : (fun x => f (S x)) = f := by funext x; simp [f, hSq]
  have eq := lineDerivWord_comp_affine S 0 f (v :: N) p
  simp only [zero_add, hi, hpS, List.map_cons, hvS] at eq
  rw [lineDerivWord_perm isOpen_univ hf.contDiffOn (perm.cons (-v)) p (Set.mem_univ _)] at eq
  change lineDeriv ℝ (lineDerivWord N f) p v = lineDeriv ℝ (lineDerivWord N f) p (-v) at eq
  rw [lineDeriv_neg] at eq
  have hz : lineDerivWord (v :: N) f p = 0 := by
    change lineDeriv ℝ (lineDerivWord N f) p v = 0
    linear_combination eq / 2
  have hnz : (M.map c).prod ≠ 0 := List.prod_ne_zero (by
    intro h
    obtain ⟨w, hw, hw'⟩ := List.mem_map.mp h
    exact hne w hw hw')
  change lineDerivWord L f p = 0
  rw [lineDerivWord_perm isOpen_univ hf.contDiffOn (List.perm_cons_erase hv) p (Set.mem_univ _)]
  apply (smul_right_inj (M := ℂ) hnz).mp
  rw [smul_zero, ← hz, lineDerivWord_cons, lineDerivWord_cons,
    show N = M.map (fun w => c w • w) from rfl, word_scale]
  exact (deriv_const_smul_field (M.map c).prod (fun t : ℝ => lineDerivWord M f (p + t • v))).symm

private theorem dense_regular (hp : ∀ v, v ≠ 0 → 0 < B v v) (s : Finset E) :
    Dense {x | ∀ v ∈ s, v ≠ 0 → B v x ≠ 0} := by
  classical
  let := FiniteDimensional.complete ℝ E
  let U : ↥(s.erase 0) → Set E := fun v => (LinearMap.ker (B v.val) : Set E)ᶜ
  have ho (v) : IsOpen (U v) :=
    ((LinearMap.ker (B v.val)).closed_of_finiteDimensional).isOpen_compl
  have hd (v) : Dense (U v) := by
    apply interior_eq_empty_iff_dense_compl.mp
    by_contra h
    have ht := (LinearMap.ker (B v.val)).eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h)
    have hz : v.val ∈ LinearMap.ker (B v.val) := by rw [ht]; exact Submodule.mem_top
    exact (hp v.val (Finset.mem_erase.mp v.property).1).ne' hz
  refine (dense_iInter_of_isOpen ho hd).mono ?_
  intro x hx v hv hne
  exact Set.mem_iInter.mp hx ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩⟩

/-- Through a regular point, choose a line meeting all the walls at distinct parameters. -/
private theorem generic_line (hp : ∀ v, v ≠ 0 → 0 < B v v)
    {L : List E} (hL : IsReflectionList B L) {x : E} (hx : ∀ v ∈ L, B v x ≠ 0) :
    ∃ (y : E) (t : E → ℝ), ∀ v ∈ L, B v (x + t v • y) = 0 ∧
      ∀ w ∈ L, w ≠ v → B w (x + t v • y) ≠ 0 := by
  classical
  let D : E × E → E := fun a => B a.1 x • a.2 - B a.2 x • a.1
  let s := L.toFinset
  obtain ⟨y, hy⟩ := (dense_regular hp (s ∪ (s ×ˢ s).image D)).nonempty
  refine ⟨y, fun v => -(B v x) / B v y, fun v hv => ?_⟩
  have hv' : v ∈ s := List.mem_toFinset.mpr hv
  have hby := hy v (Finset.mem_union_left _ hv') (hL.2.1 v hv)
  constructor
  · simp [map_add, map_smul, div_mul_cancel₀ _ hby]
  intro w hw hne hzero
  have hD : D (v, w) ≠ 0 := by
    intro h
    apply hne
    refine hL.2.2.1 v hv w hw ((B v x)⁻¹ * B w x) ?_
    have e : B v x • w = B w x • v := sub_eq_zero.mp h
    rw [mul_smul, ← e, inv_smul_smul₀ (hx v hv)]
  apply hy _ (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(v, w), Finset.mem_product.mpr ⟨hv', List.mem_toFinset.mpr hw⟩, rfl⟩)) hD
  simp only [map_add, map_smul, smul_eq_mul] at hzero
  field_simp at hzero
  simp only [D, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  linarith

private theorem Below.continuous {n : ℕ} {f : E → ℂ} (h : Below B n f) : Continuous f := by
  induction h with
  | zero | const => exact continuous_const
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale c _ ih => exact continuous_const.mul ih
  | lin w _ ih => exact (Complex.continuous_ofReal.comp (B w).continuous_of_finiteDimensional).mul ih

private theorem vanish (hp : ∀ v, v ≠ 0 → 0 < B v v) {L : List E} (hL : IsReflectionList B L)
    {r : E → ℂ} (hr : Below B L.length r)
    (hw : ∀ p v, v ∈ L → B v p = 0 → (∀ w ∈ L, w ≠ v → B w p ≠ 0) → r p = 0) :
    ∀ x, r x = 0 := by
  classical
  have hd := dense_regular hp L.toFinset
  suffices he : Set.EqOn r (fun _ => 0) {x | ∀ v ∈ L.toFinset, v ≠ 0 → B v x ≠ 0} from
    fun x => he.closure hr.continuous continuous_const (hd x)
  intro x hx
  obtain ⟨y, t, ht⟩ := generic_line hp hL (x := x)
    (fun v hv => hx v (List.mem_toFinset.mpr hv) (hL.2.1 v hv))
  obtain ⟨P, hdeg, heval⟩ := hr.restrictLine x y
  let a : Fin L.length → ℂ := fun i => t (L.get i)
  have hinj : Function.Injective a := by
    intro i j e
    have he : t (L.get i) = t (L.get j) := Complex.ofReal_injective e
    apply hL.1.get_inj_iff.mp
    by_contra hne
    apply (ht _ (L.get_mem j)).2 _ (L.get_mem i) hne
    rw [← he]
    exact (ht _ (L.get_mem i)).1
  have hz : P = 0 := by
    by_contra hn
    apply hn
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj
    · intro i
      dsimp [a]
      rw [heval]
      exact hw _ _ (L.get_mem i) (ht _ (L.get_mem i)).1 (ht _ (L.get_mem i)).2
    · rw [Fintype.card_fin]
      exact (natDegree_lt_iff_degree_lt hn).mpr hdeg
  simpa [hz] using (heval 0).symm

end ReflectionGaussian

open ReflectionGaussian in
/-- The derivative in all normal directions of a finite reflection arrangement. -/
theorem reflectionGaussian : ReflectionGaussianStatement.{u} := by
  intro E _ _ _ B hs hp L hL z x
  obtain ⟨r, hr, h⟩ := expansion hs z L
  have hz : ∀ p, r p = 0 := by
    apply vanish hp hL hr
    intro p v hv hvp hreg
    have eq := wall hs hp hL z hv hvp hreg
    have he : (L.map fun w => (B w p : ℂ)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨v, hv, by simp [hvp]⟩)
    rw [h] at eq
    simpa [he, Complex.exp_ne_zero] using eq
  change lineDerivWord L (fun y => Complex.exp (z * (B y y : ℂ))) x = _
  simp only [h, hz, add_zero]

end Langlands.Analysis
