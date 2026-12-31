import Langlands.Endoscopy.Weighted.FacetSlopeBracket
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-! # Coroot tests on the geometric Lie quotients -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Iwahori

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie
open FixesRational

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] Facet.affineBaseChange Facet.relationsFinite Facet.rootsFinite

variable {D : BasedDatum.{i,x,y}} {R I : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {v p : ToralPoint D ℚ} {d e s : ℚ}
  {W : Words I} {N : ℕ}

local notation "Ω" => SeparableClosure F
local notation "𝔤" => Additive (lieKernel C.G Ω)
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- The integer eigenvalue of the toral coroot `i` on a coordinate. -/
def eigen (i : R) : Option R → ℤ
  | none => 0
  | some a => D.datum.pairing a i

omit [Finite k] in
lemma two_ne (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N) (i : R) :
    (2 : k) ≠ 0 := by
  intro h
  exact not_dvd_two_of_good hp hr i ((ringChar.spec k 2).mp (by simpa using h))

omit [Finite k] in
/-- On the chart roots the simultaneous coroot eigenvalues separate distinct
root lines, including opposite roots, and distinguish them from the torus. -/
theorem eigen_separate (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    {a b : Option R} (hab : a ≠ b) : ∃ i : R, (eigen i a : k) ≠ eigen i b := by
  cases a with
  | none =>
    cases b with
    | none => exact (hab rfl).elim
    | some b => exact ⟨b, by simpa [eigen] using (two_ne hp hr b).symm⟩
  | some a =>
    cases b with
    | none => exact ⟨a, by simpa [eigen] using two_ne hp hr a⟩
    | some b =>
      by_contra! h
      have ha : (D.datum.pairing b a : k) = 2 := by simpa [eigen] using (h a).symm
      have hb : (D.datum.pairing a b : k) = 2 := by simpa [eigen] using h b
      have hne : a.val ≠ b.val := fun e => hab (congrArg some (Subtype.ext e))
      have hn : D.datum.root a ≠ -D.datum.root b := by
        intro hneg
        have he : D.datum.pairing a b = -2 := by
          change D.datum.toLinearMap (D.datum.root a) (D.datum.coroot b) = _
          rw [hneg,map_neg,LinearMap.neg_apply,D.datum.root_coroot_two]
        rw [he,Int.cast_neg,Int.cast_ofNat] at hb
        have hh : (2 : k) * 2 = 0 := by linear_combination -hb
        exact mul_ne_zero (two_ne hp hr a) (two_ne hp hr a) hh
      have hi := RootPairing.IsReduced.linearIndependent D.datum hne hn
      have hrank : 2 ≤ Module.finrank ℤ D.X := by simpa using hi.fintype_card_le_finrank
      have h4 : 4 < ringChar k := by
        have hp' := hp.2.1
        by_contra hle
        have he : ringChar k = 4 := by omega
        have hh := hp.1
        rw [he] at hh
        exact absurd hh (by norm_num)
      let n := D.datum.coxeterWeightIn ℤ a b
      have he : n = D.datum.pairing a b * D.datum.pairing b a := by
        simpa [n,RootPairing.coxeterWeight] using D.datum.algebraMap_coxeterWeightIn ℤ a b
      have hcast : ((4-n : ℤ) : k) = 0 := by
        rw [he,Int.cast_sub,Int.cast_mul,ha,hb]
        norm_num
      have hd : ringChar k ∣ (4-n).natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr
          ((CharP.intCast_eq_zero_iff k (ringChar k) _).mp hcast)
      have hmem : n ∈ ({0,1,2,3,4} : Set ℤ) :=
        D.datum.coxeterWeightIn_mem_set_of_isCrystallographic a b
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hmem
      have hn4 : n ≠ 4 := D.datum.coxeterWeightIn_ne_four ℤ hne hn
      have := Nat.le_of_dvd (show 0 < (4-n).natAbs by omega) hd
      omega

lemma cancel_integer {n : ℤ} (hn : (n : k) ≠ 0) {x : Layer C v d} (h : n • x = 0) : x = 0 := by
  have hn' : ν (n : Ω) = 0 := by
    rcases Int.eq_nat_or_neg n with ⟨m,rfl | rfl⟩
    · rw [Int.cast_natCast] at hn ⊢
      exact addValuation_natCast P (fun hd => hn ((ringChar.spec k m).mpr hd))
    · rw [Int.cast_neg,Int.cast_natCast,AddValuation.map_neg]
      rw [Int.cast_neg,Int.cast_natCast,neg_ne_zero] at hn
      exact addValuation_natCast P (fun hd => hn ((ringChar.spec k m).mpr hd))
  obtain ⟨X,rfl⟩ := reduce_surjective C v d x
  rw [← map_zsmul,reduce_zero_iff] at h
  obtain ⟨e,he,hX⟩ := h
  change C.splitBound v e (n • X.val) at hX
  rw [← Int.cast_smul_eq_zsmul Ω] at hX
  have hY := splitBound_smul C v (d' := e) (n : Ω)⁻¹
    (by rw [AddValuation.map_inv,hn']; simp) hX
  rw [inv_smul_smul₀ (ne_zero_of_addValuation_eq_zero hn')] at hY
  exact (reduce_zero_iff _).mpr ⟨e,he,hY⟩

/-- Projection onto one root line or the toral coordinates. -/
def component (C : Chart R P) (v : ToralPoint D ℚ) (d : ℚ) (a : Option R) :
    Layer C v d →+ Layer C v d := project C v d {a}

lemma component_sum (x : Layer C v d) : (∑ a : Option R, component C v d a x) = x := by
  simpa [component] using project_sum (fun a : Option R => a) Finset.univ (fun _ => Finset.mem_univ _) x

lemma component_off (x : Layer C v d) {a b : Option R} (h : a ≠ b) :
    component C v d a (component C v d b x) = 0 := by
  unfold component
  rw [project_inter,show ({a} : Set (Option R)) ∩ {b} = ∅ from
    Set.eq_empty_of_forall_notMem fun _ hi => h ((Set.mem_singleton_iff.mp hi.1).symm.trans
      (Set.mem_singleton_iff.mp hi.2)),project_empty]

lemma component_pure (p : ToralPoint D ℚ) (x : Layer C v d) (a : Option R) :
    (slices C v p d).Pure (slope v p a) (component C v d a x) := by
  change project C v d {i | slope v p i = slope v p a} (project C v d {a} x) = _
  have hs : {a} ⊆ {i : Option R | slope v p i = slope v p a} := Set.singleton_subset_iff.mpr rfl
  rw [project_inter,Set.inter_eq_right.mpr hs]
  rfl

lemma component_proj (p : ToralPoint D ℚ) (x : Layer C v d) (a : Option R) (s : ℚ) :
    component C v d a ((slices C v p d).proj s x) =
      if slope v p a = s then component C v d a x else 0 := by
  change project C v d {a} (project C v d {i | slope v p i = s} x) = _
  rw [project_inter]
  split_ifs with h
  · have hs : {a} ⊆ {i : Option R | slope v p i = s} := Set.singleton_subset_iff.mpr h
    rw [Set.inter_eq_left.mpr hs]
    rfl
  · rw [show {a} ∩ {i : Option R | slope v p i = s} = ∅ from by
          ext i; by_cases hi : i = a <;> simp [hi,h],project_empty]

lemma component_pure_off {x : Layer C v d} (hx : (slices C v p d).Pure s x)
    {a : Option R} (ha : slope v p a ≠ s) : component C v d a x = 0 := by
  change (slices C v p d).proj s x = x at hx
  rw [← hx,component_proj,ite_eq_right ha]

/-- The coroot vector in depth zero. -/
def corootClass (C : Chart R P) (v : ToralPoint D ℚ) (i : R) : Layer C v 0 :=
  reduce C v 0 ⟨_,bound_coroot C v i⟩

lemma coroot_pure (C : Chart R P) (v p : ToralPoint D ℚ) (i : R) :
    (slices C v p 0).Pure 0 (corootClass C v i) := by
  change project C v 0 {a | slope v p a = 0} _ = _
  unfold corootClass
  rw [project_reduce]
  apply congrArg (reduce C v 0)
  apply Subtype.ext
  apply C.expand.symm.injective
  simp [mask_apply,Set.indicator,slope,coordShift]
  rfl

lemma mask_torus (X : 𝔤) : mask C {none} X = C.expand ((C.expand.symm X).1,0) := by
  apply C.expand.symm.injective
  simp [mask_apply,Set.indicator]
  rfl

lemma mask_root (a : R) (X : 𝔤) : mask C {some a} X = (C.expand.symm X).2 a • C.root a := by
  classical
  apply C.expand.symm.injective
  rw [mask_apply,map_smul,Denominator.expand_symm_root]
  apply Prod.ext
  · simp [Set.indicator]
  · funext b
    by_cases hb : b = a <;> simp [Set.indicator,hb]

namespace IntegralBracket
variable (h : IntegralBracket C)

lemma eval_component (i : R) (a : Option R) (x : Layer C v d) :
    h.bracket v d (corootClass C v i) (component C v d a x) = eigen i a • component C v d a x := by
  obtain ⟨X,rfl⟩ := reduce_surjective C v d x
  unfold component corootClass
  rw [project_reduce,bracket_reduce,← map_zsmul]
  apply congrArg (reduce C v d)
  apply Subtype.ext
  change ⁅C.expand (toralCoroot Ω i,0),mask C {a} X.val⁆ = eigen i a • mask C {a} X.val
  cases a with
  | none => rw [mask_torus,torus_lie_torus,eigen,zero_smul]
  | some b =>
    rw [mask_root,lie_smul,torus_lie_root,toralCoroot_apply,smul_comm,eigen,
      Int.cast_smul_eq_zsmul]
    rfl

lemma component_eval (i : R) (a : Option R) (x : Layer C v d) :
    component C v d a (h.bracket v d (corootClass C v i) x) = eigen i a • component C v d a x := by
  classical
  conv_lhs => rw [← component_sum x]
  rw [map_sum,map_sum,Finset.sum_eq_single a]
  · rw [h.eval_component,map_zsmul]
    unfold component
    rw [project_inter,Set.inter_self]
  · intro b _ hb
    rw [h.eval_component,map_zsmul,component_off _ hb.symm,smul_zero]
  · simp

lemma coroot_commute (v : ToralPoint D ℚ) (i j : R) :
    h.bracket v 0 (corootClass C v i) (corootClass C v j) = 0 := by
  unfold corootClass
  rw [bracket_reduce]
  apply (reduce_zero_iff _).mpr
  refine ⟨1,zero_lt_one,?_⟩
  simpa [torus_lie_torus] using (splitBound_zero C v 1)

lemma skew (x y : Layer C v 0) : -h.bracket v 0 y x = h.bracket v 0 x y := by
  obtain ⟨X,rfl⟩ := reduce_surjective C v 0 x
  obtain ⟨Y,rfl⟩ := reduce_surjective C v 0 y
  rw [bracket_reduce,bracket_reduce,← map_neg]
  exact congrArg (reduce C v 0) (Subtype.ext (lie_skew _ _))

end IntegralBracket

lemma no_higher_weight (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (h : IntegralBracket C) (a : Option R) (hl : slope v p a < s) (x : Layer C v d)
    (hx : (slices C v p d).Pure s x)
    (he : ∀ i, h.bracket v d (corootClass C v i) x = eigen i a • x) : x = 0 := by
  rw [← component_sum x]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : a = b
  · subst b
    exact component_pure_off hx hl.ne
  obtain ⟨i,hi⟩ := eigen_separate hp hr hb
  have hn : ((eigen i a - eigen i b : ℤ) : k) ≠ 0 := by rw [Int.cast_sub]; exact sub_ne_zero.mpr hi
  apply cancel_integer hn
  rw [sub_smul,← h.component_eval,he,map_zsmul,sub_self]

variable {g l : rationalPoints C.G}

/-- The moving coordinates of the normalized images of the coroots. -/
def sample (hg : g ∈ C.fixer v) (hgp : g ∈ C.fixer p) (i : R) : Layer C v 0 :=
  component C v 0 (some i) ((triangular hg hgp 0).normalized 0 (corootClass C v i))

/-- Equality of the samples implies slope preservation on every quotient for
the relative element. -/
theorem pure_of_sample (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy W)
    (hg : g ∈ C.fixer v) (hgp : g ∈ C.fixer p) (hl : l ∈ C.fixer v) (hlp : l ∈ C.fixer p)
    (he : ∀ i, 0 < slope v p (some i) → sample hg hgp i = sample hl hlp i)
    (x : Layer C v d) (hx : (slices C v p d).Pure s x) :
    (slices C v p d).Pure s (onLayer ((C.fixer v).mul_mem ((C.fixer v).inv_mem hg) hl) d x) := by
  let h := integralBracket hp hr hw
  have hc (i : R) :
      (triangular hg hgp 0).normalized 0 (corootClass C v i) =
      (triangular hl hlp 0).normalized 0 (corootClass C v i) := by
    refine Slices.normalized_coroots (h.homogeneous v p 0) (h.intertwines hg hgp 0)
      (h.intertwines hl hlp 0) (coroot_pure C v p) (h.coroot_commute v)
      (fun i => component C v 0 (some i)) ?_ ?_ ?_ i
    · intro i j y z hy heq
      have hu := congrArg (component C v 0 (some i)) heq
      rw [map_add,← h.skew y,map_neg,h.component_eval,h.component_eval,hy,smul_zero,
        neg_zero,zero_add,map_zero] at hu
      exact cancel_integer (n := eigen i (some i)) (k := k)
        (by simpa [eigen] using two_ne hp hr i) hu
    · intro r hr y hy hzero
      rw [← component_sum y]
      refine Finset.sum_eq_zero fun a _ => ?_
      cases a with
      | none => exact component_pure_off hy (by simpa [slope,coordShift] using hr.ne)
      | some i => exact hzero i
    · intro i r hr
      rw [component_proj,component_proj]
      split_ifs with heq
      · exact he i (heq.symm ▸ hr)
      · rfl
  have hs (a : Option R) (y : Layer C v d) :
      (triangular hg hgp d).normalized (slope v p a) (component C v d a y) =
      (triangular hl hlp d).normalized (slope v p a) (component C v d a y) :=
    Slices.normalized_eigen (h.homogeneous v p d) (h.intertwines hg hgp d)
      (h.intertwines hl hlp d) (coroot_pure C v p) hc (component_pure p y a)
      (fun i => eigen i a) (fun i => h.eval_component i a y)
      (fun _ hr' => no_higher_weight hp hr h a hr')
  rw [← onLayer_mul ((C.fixer v).inv_mem hg) hl]
  apply (triangular hg hgp d).pure_of_normalized_eq (triangular hl hlp d) hx
  intro y hy
  unfold Slices.Triangular.normalized
  rw [← component_sum y]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : slope v p a = s
  · rw [← ha]
    exact hs a y
  · rw [component_pure_off hy ha]
    simp

end Langlands.Endoscopy.Weighted.Facet.Iwahori
