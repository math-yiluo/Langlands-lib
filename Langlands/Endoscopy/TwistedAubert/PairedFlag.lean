import Langlands.BaseChange.TwistedCharacter.Exactness

/-! # Simultaneous lifts for a filtration and its transform -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open Finset
open scoped Classical

universe v
variable {k : ℕ} {V : Type v} [AddCommGroup V] [Module ℂ V]
  {W : Fin k → Type v} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {T : Module.End ℂ V}

/-- The quotient maps are only used on the corresponding filtration steps.
Compatibility is only imposed where both quotient maps are defined on their steps. -/
structure PairedFlag (T : Module.End ℂ V) (W : Fin k → Type v)
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] where
  F : ℕ → Submodule ℂ V
  mono : Monotone F
  first : F 0 = ⊥
  last : F k = ⊤
  p : ∀ i, V →ₗ[ℂ] W i
  onto : ∀ i w, ∃ x ∈ F (i.val + 1), p i x = w
  exact : ∀ i x, x ∈ F (i.val + 1) → (p i x = 0 ↔ x ∈ F i.val)
  partner : Equiv.Perm (Fin k)
  move : ∀ i, W i ≃ₗ[ℂ] W (partner i)
  compatible : ∀ i x, x ∈ F (i.val + 1) → T x ∈ F ((partner i).val + 1) →
    p (partner i) (T x) = move i (p i x)

namespace PairedFlag
variable (A : PairedFlag T W)

theorem lower_zero (i : Fin k) {x : V} (hx : x ∈ A.F i.val) : A.p i x = 0 :=
  (A.exact i x (A.mono (Nat.le_succ _) hx)).mpr hx

/-- Lift a vector in grade `i` so its transform has no component above the
partner grade. Remove those higher components one at a time. -/
theorem lift (i : Fin k) (w : W i) :
    ∃ x ∈ A.F (i.val+1), T x ∈ A.F ((A.partner i).val+1) ∧ A.p i x = w := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have lower (a : ℕ) (ha : a ≤ k) (x : V) (hx : x ∈ A.F (i.val+1))
        (ht : T x ∈ A.F a) (hp : A.p i x = w) :
        ∃ y ∈ A.F (i.val+1), T y ∈ A.F ((A.partner i).val+1) ∧ A.p i y = w := by
      induction a generalizing x with
      | zero => exact ⟨x,hx,A.mono (Nat.zero_le _) ht,hp⟩
      | succ a rec =>
        by_cases h : a ≤ (A.partner i).val
        · exact ⟨x,hx,A.mono (Nat.succ_le_succ h) ht,hp⟩
        obtain ⟨j,hj⟩ := A.partner.surjective ⟨a,ha⟩
        have hj' : (A.partner j).val = a := congrArg Fin.val hj
        have hne : i ≠ j := fun he => h (by rw [he,hj'])
        rw [← hj'] at ht
        rcases lt_or_gt_of_ne hne with hij|hji
        · have hxj : x ∈ A.F j.val := A.mono (show i.val+1 ≤ j.val from hij) hx
          have he := A.compatible j x (A.mono (Nat.le_succ _) hxj) ht
          rw [A.lower_zero j hxj,map_zero] at he
          have he' := (A.exact _ _ ht).mp he
          rw [hj'] at he'
          exact rec (Nat.le_of_succ_le ha) x hx he' hp
        · obtain ⟨z,hz,htz,hpz⟩ := ih j hji ((A.move j).symm (A.p (A.partner j) (T x)))
          have he := A.compatible j z hz htz
          rw [hpz,LinearEquiv.apply_symm_apply] at he
          have hz' : z ∈ A.F i.val := A.mono (show j.val+1 ≤ i.val from hji) hz
          refine rec (Nat.le_of_succ_le ha) (x-z)
            (Submodule.sub_mem _ hx (A.mono (Nat.le_succ _) hz')) ?_ ?_
          · rw [map_sub,← hj']
            apply (A.exact _ _ (Submodule.sub_mem _ ht htz)).mp
            rw [map_sub,he,sub_self]
          · rw [map_sub,A.lower_zero i hz',sub_zero,hp]
    obtain ⟨x,hx,hp⟩ := A.onto i w
    exact lower k le_rfl x hx (by rw [A.last]; trivial) hp

theorem sections :
    ∃ s : ∀ i, W i →ₗ[ℂ] V, ∀ i w, s i w ∈ A.F (i.val+1) ∧
      T (s i w) ∈ A.F ((A.partner i).val+1) ∧ A.p i (s i w) = w := by
  suffices ∀ i : Fin k, ∃ s : W i →ₗ[ℂ] V, ∀ w, s w ∈ A.F (i.val+1) ∧
      T (s w) ∈ A.F ((A.partner i).val+1) ∧ A.p i (s w) = w by
    choose s hs using this
    exact ⟨s,hs⟩
  intro i
  let U := A.F (i.val+1) ⊓ (A.F ((A.partner i).val+1)).comap T
  let q := A.p i ∘ₗ U.subtype
  have hq : LinearMap.range q = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro w
    obtain ⟨x,hx,ht,hp⟩ := A.lift i w
    exact ⟨⟨x,hx,ht⟩,hp⟩
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective hq
  exact ⟨U.subtype ∘ₗ s,fun w => ⟨(s w).property.1,(s w).property.2,LinearMap.congr_fun hs w⟩⟩

private theorem sum_onto (s : ∀ i, W i →ₗ[ℂ] V)
    (hs : ∀ i w, s i w ∈ A.F (i.val+1) ∧ A.p i (s i w) = w) :
    LinearMap.range (∑ i, s i ∘ₗ (LinearMap.proj i : (∀ j, W j) →ₗ[ℂ] W i)) = ⊤ := by
  let S : (∀ i, W i) →ₗ[ℂ] V := ∑ i, s i ∘ₗ LinearMap.proj i
  have hmem (i : Fin k) (w : W i) : s i w ∈ LinearMap.range S := by
    refine ⟨Pi.single i w,?_⟩
    dsimp [S]
    rw [LinearMap.sum_apply,sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hle (a : ℕ) (ha : a ≤ k) : A.F a ≤ LinearMap.range S := by
    induction a with
    | zero => rw [A.first]; exact bot_le
    | succ a ih =>
      let i : Fin k := ⟨a,ha⟩
      intro x hx
      obtain ⟨hm,he⟩ := hs i (A.p i x)
      have hsub : x - s i (A.p i x) ∈ A.F a := by
        apply (A.exact i _ (Submodule.sub_mem _ hx hm)).mp
        rw [map_sub,he,sub_self]
      exact (sub_add_cancel x (s i (A.p i x))) ▸
        (LinearMap.range S).add_mem (ih (Nat.le_of_succ_le ha) hsub) (hmem _ _)
  exact top_unique (A.last ▸ hle k le_rfl)

private theorem support (F : ℕ → Submodule ℂ V) (hm : Monotone F)
    (e : Equiv.Perm (Fin k)) (s : ∀ i, W i →ₗ[ℂ] V)
    (hs : ∀ i w, s i w ∈ F ((e i).val+1))
    (hker : ∀ i w, s i w ∈ F (e i).val → w = 0)
    (x : ∀ i, W i) (a : ℕ) (hx : ∑ i, s i (x i) ∈ F a) :
    ∀ i, a ≤ (e i).val → x i = 0 := by
  intro i hi
  by_contra hne
  let I := univ.filter fun j => x j ≠ 0
  obtain ⟨j,hj,hmax⟩ := exists_max_image I (fun j => (e j).val)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hne⟩⟩
  have hle := hi.trans (hmax i (mem_filter.mpr ⟨mem_univ _,hne⟩))
  have hsum : ∑ l ∈ univ.erase j, s l (x l) ∈ F (e j).val := by
    apply Submodule.sum_mem
    intro l hl
    by_cases h : x l = 0
    · rw [h,map_zero]
      exact Submodule.zero_mem _
    have hne' : (e l).val ≠ (e j).val :=
      fun he => (mem_erase.mp hl).1 (e.injective (Fin.ext he))
    exact hm (Nat.succ_le_of_lt (lt_of_le_of_ne
      (hmax l (mem_filter.mpr ⟨mem_univ _,h⟩)) hne')) (hs _ _)
  rw [← add_sum_erase _ _ (mem_univ j)] at hx
  exact (mem_filter.mp hj).2 (hker j (x j) ((Submodule.add_mem_iff_left _ hsum).mp (hm hle hx)))

/-- Coordinates for a simultaneous splitting. Each projection vanishes on
the earlier steps in both orders and restricts to the original quotient. -/
structure Splitting where
  s : ∀ i, W i →ₗ[ℂ] V
  q : ∀ i, V →ₗ[ℂ] W i
  total : ∑ i, s i ∘ₗ q i = LinearMap.id
  inside : ∀ i w, s i w ∈ A.F (i.val+1)
  transformed : ∀ i w, T (s i w) ∈ A.F ((A.partner i).val+1)
  section_eq : ∀ i w, A.p i (s i w) = w
  agrees : ∀ i x, x ∈ A.F (i.val+1) → q i x = A.p i x
  vanish : ∀ i x, T x ∈ A.F (A.partner i).val → q i x = 0

theorem splitting : Nonempty A.Splitting := by
  obtain ⟨s,hs⟩ := A.sections
  let S : (∀ i, W i) →ₗ[ℂ] V := ∑ i, s i ∘ₗ LinearMap.proj i
  obtain ⟨q,hq⟩ := S.exists_rightInverse_of_surjective
    (A.sum_onto s fun i w => ⟨(hs i w).1,(hs i w).2.2⟩)
  have he (x : V) : ∑ i, s i (q x i) = x := by
    simpa [S,LinearMap.sum_apply] using LinearMap.congr_fun hq x
  refine ⟨⟨s,fun i => LinearMap.proj i ∘ₗ q,?_,fun i w => (hs i w).1,
    fun i w => (hs i w).2.1,fun i w => (hs i w).2.2,?_,?_⟩⟩
  · ext x
    rw [LinearMap.sum_apply]
    exact he x
  · intro i x hx
    have hk (j : Fin k) (w : W j) (hw : s j w ∈ A.F j.val) : w = 0 :=
      (hs j w).2.2.symm.trans (A.lower_zero j hw)
    have hu : ∀ j : Fin k, i.val+1 ≤ j.val → q x j = 0 :=
      support A.F A.mono (Equiv.refl _) s (fun j w => (hs j w).1) hk (q x) _
        (by rw [he]; exact hx)
    change q x i = A.p i x
    conv_rhs => rw [← he x, map_sum]
    rw [sum_eq_single i]
    · exact (hs i _).2.2.symm
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with h|h
      · exact A.lower_zero i (A.mono (show j.val+1 ≤ i.val from h) (hs _ _).1)
      · rw [hu j h,map_zero,map_zero]
    · simp
  · intro i x hx
    have hk (j : Fin k) (w : W j) (hw : T (s j w) ∈ A.F (A.partner j).val) : w = 0 := by
      have h := A.compatible j _ (hs j w).1 (hs j w).2.1
      rw [A.lower_zero _ hw,(hs j w).2.2] at h
      exact (A.move j).injective (h.symm.trans (map_zero _).symm)
    exact support (fun a => (A.F a).comap T)
      (fun _ _ ha => Submodule.comap_mono (A.mono ha)) A.partner s
      (fun j w => (hs j w).2.1) hk (q x) (A.partner i).val
      (by rw [he]; exact hx) i le_rfl

end PairedFlag
end Langlands.Endoscopy.TwistedAubert
