import Mathlib.Basic.Complex.Basic
import Langlands.Representation.FiniteTensorIsotypy

/-! # Finite interpolation and descent to a tensor of quotients -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.TensorInterpolation

open Function
open scoped Classical TensorProduct

variable {ι B W : Type*} [Fintype ι] [AddCommGroup W] [Module ℂ W]
  {G P : ι → Type*} [∀ i, Group (G i)] [∀ i, AddCommGroup (P i)] [∀ i, Module ℂ (P i)]

/-- Evaluation on a family of points with finitely many variable coordinates.
The local factors may be replaced arbitrarily, and interpolation in each
coordinate recovers any vector from finitely many such replacements. -/
structure Model (W B : Type*) [AddCommGroup W] [Module ℂ W]
    (G P : ι → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module ℂ (P i)] where
  ev : (∀ i, G i) → B → W →ₗ[ℂ] ℂ
  val : ∀ i, G i → P i →ₗ[ℂ] ℂ
  sep : ∀ f g, (∀ x b, ev x b f = ev x b g) → f = g
  replace : ∀ (i : ι) (f : W) (q : G i) (p : P i), ∃ g : W, ∀ x b,
    ev x b g = ev (update x i q) b f * val i (x i) p
  expand : ∀ (i : ι) (f : W) (Z : Submodule ℂ W),
    (∀ (q : G i) (p : P i) (g : W), (∀ x b,
      ev x b g = ev (update x i q) b f * val i (x i) p) → g ∈ Z) → f ∈ Z

variable (M : Model W B G P)

private def fill (s : Finset ι) (z x : ∀ i, G i) : ∀ i, G i :=
  fun i => if i ∈ s then z i else x i

private def Form (f g : W) (s : Finset ι) (z : ∀ i, G i) (p : ∀ i, P i) : Prop :=
  ∀ x b, M.ev x b g = M.ev (fill s z x) b f * ∏ i ∈ s, M.val i (x i) (p i)

omit [Fintype ι] [∀ i, Group (G i)] in
private theorem insert_form {s : Finset ι} {i : ι} (hi : i ∉ s) {z : ∀ i, G i}
    {p : ∀ i, P i} {f g h : W} (hg : Form M f g s z p)
    (hh : ∀ x b, M.ev x b h = M.ev (update x i (z i)) b g * M.val i (x i) (p i)) :
    Form M f h (insert i s) z p := by
  intro x b
  have he : fill s z (update x i (z i)) = fill (insert i s) z x := by
    funext j
    by_cases hj : j = i
    · subst j; simp [fill]
    · simp [fill, hj]
  rw [hh, hg, he, Finset.prod_insert hi, mul_assoc, mul_comm _ (M.val i _ _)]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]

omit [Fintype ι] [∀ i, Group (G i)] in
private theorem exists_form (f : W) (s : Finset ι) (z : ∀ i, G i) (p : ∀ i, P i) :
    ∃ g, Form M f g s z p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f, fun x b => by unfold fill; simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨h, hh⟩ := M.replace i g (z i) (p i)
    exact ⟨h, insert_form M hi hg hh⟩

private theorem mem_of_all_forms (f : W) (Z : Submodule ℂ W)
    (hZ : ∀ (g : W) (z : ∀ i, G i) (p : ∀ i, P i),
      (∀ x b, M.ev x b g = M.ev z b f * ∏ i, M.val i (x i) (p i)) → g ∈ Z) : f ∈ Z := by
  have aux (s : Finset ι) (g : W) (z : ∀ i, G i) (p : ∀ i, P i) (hg : Form M f g s z p) : g ∈ Z := by
    revert g z p
    refine Finset.strongDownwardInductionOn (p := fun s => ∀ g z p, Form M f g s z p → g ∈ Z) s ?_ (Finset.card_le_univ _)
    intro s ih _ g z p hg
    by_cases hs : s = Finset.univ
    · subst s; exact hZ g z p (by unfold Form fill at hg; simpa using hg)
    · obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.eq_univ_of_forall hs)
      apply M.expand i
      intro q a h hh
      apply ih (Finset.card_le_univ _) (Finset.ssubset_insert hi) h (update z i q) (update p i a)
      apply insert_form M hi (g := g)
      · intro x b
        have he : fill s (update z i q) x = fill s z x := by
          funext j
          by_cases hj : j = i
          · subst j; simp [fill, hi]
          · simp [fill, hj]
        rw [hg, he]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
      · simpa only [update_self] using hh
  exact aux ∅ f 1 0 (fun x b => by unfold fill; simp)

omit [∀ i, Group (G i)] in
private theorem exists_product (f : W) (z : ∀ i, G i) :
    ∃ L : MultilinearMap ℂ P W, ∀ p x b,
      M.ev x b (L p) = M.ev z b f * ∏ i, M.val i (x i) (p i) := by
  have h (p : ∀ i, P i) : ∃ g, ∀ x b,
      M.ev x b g = M.ev z b f * ∏ i, M.val i (x i) (p i) := by
    obtain ⟨g, hg⟩ := exists_form M f Finset.univ z p
    unfold Form fill at hg
    exact ⟨g, by simpa using hg⟩
  choose l hl using h
  let A (x : ∀ i, G i) := (MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap (fun i => M.val i (x i))
  have he (p x b) : M.ev x b (l p) = M.ev z b f * A x p := hl p x b
  refine ⟨{ toFun := l, map_update_add' := ?_, map_update_smul' := ?_ }, hl⟩
  · intro _ p i u v
    apply M.sep
    intro x b
    rw [map_add, he, he, he, (A x).map_update_add, mul_add]
  · intro _ p i c u
    apply M.sep
    intro x b
    rw [map_smul, he, he, (A x).map_update_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]

variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

private theorem descent (L : MultilinearMap ℂ P Y) (q : ∀ i, P i →ₗ[ℂ] V i)
    (hs : ∀ i, Surjective (q i))
    (hk : ∀ i p u, q i u = 0 → L (update p i u) = 0) :
    ∃ T : (⨂[ℂ] i, V i) →ₗ[ℂ] Y, ∀ p, T (PiTensorProduct.tprod ℂ (fun i => q i (p i))) = L p := by
  choose a ha using fun i => (q i).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (hs i))
  refine ⟨PiTensorProduct.lift (L.compLinearMap a), fun p => ?_⟩
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply]
  have aux (s : Finset ι) (p' : ∀ i, P i) (h : ∀ i, q i (p' i) = q i (p i))
      (he : ∀ i ∉ s, p' i = p i) : L p' = L p := by
    induction s using Finset.induction_on generalizing p' with
    | empty => exact congrArg L (funext fun i => he i (by simp))
    | @insert i s hi ih =>
      have hz := hk i p' (p' i - p i) (by rw [map_sub, h, sub_self])
      change L.toLinearMap p' i (p' i - p i) = 0 at hz
      rw [map_sub, sub_eq_zero] at hz
      change L (update p' i (p' i)) = L (update p' i (p i)) at hz
      rw [update_eq_self] at hz
      refine hz.trans (ih _ (fun j => ?_) (fun j hj => ?_))
      · by_cases hji : j = i
        · subst j; simp
        · rw [update_of_ne hji, h]
      · by_cases hji : j = i
        · subst j; simp
        · rw [update_of_ne hji, he j (by simp [hj, hji])]
  exact aux Finset.univ _ (fun i => LinearMap.congr_fun (ha i) (q i (p i))) (by simp)
/-- A common line in the remaining variables suffices for a single tensor
image. The map `r` kills the local kernels on every equivariant family. -/
theorem exists_tensor_image (good : W → Prop)
    (line : ∀ f, good f → ∀ g, good g → ∀ x z b d,
      M.ev x b f * M.ev z d g = M.ev x d f * M.ev z b g)
    (ρ : ∀ i, Representation ℂ (G i) (P i)) (σ : ∀ i, Representation ℂ (G i) (V i))
    (π : ∀ i, Representation ℂ (G i) Y)
    (hval : ∀ i a x u, M.val i x (ρ i a u) = M.val i (x * a) u)
    (q : ∀ i, P i →ₗ[ℂ] V i) (hs : ∀ i, Surjective (q i))
    (hq : ∀ i a u, q i (ρ i a u) = σ i a (q i u))
    (r : W →ₗ[ℂ] Y) (Z : Submodule ℂ Y) (hr : ∀ f, r f ∈ Z)
    (hlocal : ∀ i (T : P i →ₗ[ℂ] W), (∀ a u x b,
      M.ev x b (T (ρ i a u)) = M.ev (update x i (x i * a)) b (T u)) →
        (∀ u, q i u = 0 → r (T u) = 0) ∧ (∀ a u, r (T (ρ i a u)) = π i a (r (T u)))) :
    ∃ T : (⨂[ℂ] i, V i) →ₗ[ℂ] Y, (∀ y, T y ∈ Z) ∧
      (∀ i a y, T (TensorIsotypy.slotRep σ i a y) = π i a (T y)) ∧
      ∀ f, good f → r f ∈ LinearMap.range T := by
  by_cases hn : ∃ f, good f ∧ ∃ z d, M.ev z d f ≠ 0
  case neg =>
    refine ⟨0, fun y => Z.zero_mem, by simp, fun f hf => ?_⟩
    have he : f = 0 := M.sep _ _ fun x b => by
      rw [map_zero]
      exact of_not_not fun h => hn ⟨f, hf, x, b, h⟩
    rw [he, map_zero]; exact Submodule.zero_mem _
  obtain ⟨f, hf, z, d, hd⟩ := hn
  obtain ⟨L, hL⟩ := exists_product M f z
  have key (i : ι) (p : ∀ i, P i) := hlocal i (L.toLinearMap p i) (by
    intro a u x b
    change M.ev x b (L (update p i _)) = M.ev _ b (L (update p i _))
    rw [hL, hL]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j; simp [hval]
    · simp [hj])
  obtain ⟨T, hT⟩ := descent (r.compMultilinearMap L) q hs (fun i p => (key i p).1)
  have eval (p : ∀ i, P i) : T (PiTensorProduct.tprod ℂ (fun i => q i (p i))) = r (L p) := hT p
  have lift (y : ∀ i, V i) : ∃ p : ∀ i, P i, y = fun i => q i (p i) := by
    choose p hp using fun i => hs i (y i)
    exact ⟨p, (funext hp).symm⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · intro y
    induction y using PiTensorProduct.induction_on with
    | add x y hx hy => rw [map_add]; exact Z.add_mem hx hy
    | smul_tprod c y =>
      obtain ⟨p, rfl⟩ := lift y
      rw [map_smul, eval]; exact Z.smul_mem c (hr _)
  · intro i a y
    induction y using PiTensorProduct.induction_on with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | smul_tprod c y =>
      obtain ⟨p, rfl⟩ := lift y
      have he : update (fun j => q j (p j)) i (σ i a (q i (p i))) =
          fun j => q j (update p i (ρ i a (p i)) j) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [hq]
        · simp [hj]
      rw [map_smul, map_smul, map_smul, map_smul, TensorIsotypy.slotRep_tprod, he, eval, eval]
      have h := (key i p).2 a (p i)
      change r (L (update p i _)) = π i a (r (L (update p i (p i)))) at h
      rw [update_eq_self] at h
      rw [h]
  · intro g hg
    change g ∈ (LinearMap.range T).comap r
    apply mem_of_all_forms M
    intro w x p hw
    let c := M.ev x d g / M.ev z d f
    have he : w = c • L p := by
      apply M.sep
      intro y b
      rw [map_smul, hw, hL, smul_eq_mul, ← mul_assoc]
      congr 1
      rw [show c * M.ev z b f = M.ev x d g * M.ev z b f / M.ev z d f from div_mul_eq_mul_div ..]
      exact (eq_div_iff hd).mpr (line g hg f hf x z b d)
    rw [he]
    exact Submodule.smul_mem _ c (show r (L p) ∈ LinearMap.range T from ⟨_, eval p⟩)

end Langlands.KazhdanPatterson.TensorInterpolation
