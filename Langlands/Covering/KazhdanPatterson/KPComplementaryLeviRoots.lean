import Langlands.Covering.KazhdanPatterson.KPLeviScalarRay

/-! # Relative scalars for complementary Levi subgroups -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson.KPLeviClass.Grouping

open GeneralLinear (BlockShape)
open scoped Classical

variable {r n : ℕ} {F : Type} [Field F] {B : BlockShape r} {i : Fin B.length}
  (D E : Grouping B i)
local notation "I" => Fin B.length

/-- The larger block containing the given small block. -/
def part (k : I) : Fin D.L.length := (D.e.symm k).1

theorem part_apply (j : Fin D.L.length) (k : Fin (D.P j).length) : D.part (D.e ⟨j,k⟩) = j := by
  simp [part]

/-- The two spaces of blockwise constant real functions span all real functions
on the small blocks, with intersection the constant functions. -/
def Complementary : Prop :=
  (∀ t : I → ℝ, ∃ (u : Fin D.L.length → ℝ) (v : Fin E.L.length → ℝ),
    ∀ k, u (D.part k) - v (E.part k) = t k) ∧
  (∀ (u : Fin D.L.length → ℝ) (v : Fin E.L.length → ℝ),
    (∀ k, u (D.part k) = v (E.part k)) → ∀ j, u j = u D.anchor)

variable {D E}

/-- Cut the real solution for each single-coordinate vector into two level sets.
This produces a multiplicative solution over any commutative group. -/
theorem Complementary.factor {A : Type*} [CommGroup A] (h : D.Complementary E) (b : I → A) :
    ∃ (u : Fin D.L.length → A) (v : Fin E.L.length → A), ∀ k, u (D.part k) / v (E.part k) = b k := by
  choose x y he using fun a : I => h.1 (fun k => if k = a then 1 else 0)
  let f := fun (a : I) (z : ℝ) => if z = x a (D.part a) then b a else 1
  refine ⟨fun j => ∏ a, f a (x a j), fun j => ∏ a, f a (y a j), fun k => ?_⟩
  rw [← Finset.prod_div_distrib, Finset.prod_eq_single k]
  · have hy : y k (E.part k) ≠ x k (D.part k) := by
      intro hc
      have hk := he k k
      simp only [hc, sub_self] at hk
      exact zero_ne_one hk
    simp [f, hy]
  · intro a _ hak
    have hk := he a k
    rw [ite_eq_right (Ne.symm hak)] at hk
    rw [sub_eq_zero.mp hk, div_self']
  · simp

variable (D E)

/-- Restrict the outer scalars of the first grouping to each block of the second,
normalizing at the distinguished small block of that part. -/
def restrictRoots (b : D.Outer n F) : E.Inner n F := fun j =>
  ⟨fun k => b.val (D.part (E.e ⟨j,k⟩)) / b.val (D.part (E.e ⟨j,E.pivot j⟩)), div_self' _⟩

variable {D E}

theorem Complementary.restrictRoots_injective (h : D.Complementary E) :
    Function.Injective (D.restrictRoots E (n := n) (F := F)) := by
  intro a b hab
  let f := fun j => a.val j / b.val j
  let v := fun j => f (D.part (E.e ⟨j,E.pivot j⟩))
  have he (k : I) : f (D.part k) = v (E.part k) := by
    obtain ⟨⟨j,l⟩, rfl⟩ := E.e.surjective k
    rw [part_apply]
    have hl := congrFun (congrArg Subtype.val (congrFun hab j)) l
    dsimp only [restrictRoots] at hl
    exact (div_eq_div_iff_mul_eq_mul.mpr (by
      rw [mul_comm (a.val (D.part (E.e ⟨j, E.pivot j⟩)))]
      exact div_eq_div_iff_mul_eq_mul.mp hl))
  let φ := fun z : rootsOfUnity n F => if z = 1 then (0 : ℝ) else 1
  have hc := h.2 (φ ∘ f) (φ ∘ v) (fun k => congrArg φ (he k))
  apply Subtype.ext
  funext j
  have hφ := hc j
  simp only [Function.comp_apply, φ, f, a.property, b.property, div_self'] at hφ
  by_contra hne
  rw [ite_eq_right (mt div_eq_one.mp hne)] at hφ
  exact one_ne_zero hφ

theorem Complementary.restrictRoots_surjective (h : D.Complementary E) :
    Function.Surjective (D.restrictRoots E (n := n) (F := F)) := by
  intro a
  let b := fun k : I => (a (E.e.symm k).1).val (E.e.symm k).2
  obtain ⟨u, v, he⟩ := h.factor b
  have hv (j : Fin E.L.length) (k : Fin (E.P j).length) :
      u (D.part (E.e ⟨j,k⟩)) / v j = (a j).val k := by
    have heq := he (E.e ⟨j,k⟩)
    rw [part_apply] at heq
    exact heq.trans (congrArg (fun p : Σ j, Fin (E.P j).length => (a p.1).val p.2)
      (E.e.symm_apply_apply ⟨j,k⟩))
  refine ⟨⟨fun j => u j / u D.anchor, div_self' _⟩, ?_⟩
  funext j
  apply Subtype.ext
  funext k
  have hp := hv j (E.pivot j)
  rw [(a j).property, div_eq_one] at hp
  dsimp only [restrictRoots]
  rw [div_div_div_cancel_right, hp, hv]

/-- The scalar bijection for complementary intermediate Levi subgroups. -/
def Complementary.rootEquiv (h : D.Complementary E) (n : ℕ) (F : Type) [Field F] :
    D.Outer n F ≃ E.Inner n F :=
  Equiv.ofBijective (D.restrictRoots E) ⟨h.restrictRoots_injective, h.restrictRoots_surjective⟩

/-- Restriction of a translation differs from the normalized translation only
by a scalar in the center of the entire part. -/
theorem component_outerTranslate (D E : Grouping B i) (x : B.Levi F) (b : D.Outer n F)
    (j : Fin E.L.length) :
    E.component (D.outerTranslate x b) j = translate (E.P j)
      (translate (E.P j) (E.component x j) (D.restrictRoots E b j).val)
      (fun _ => b.val (D.part (E.e ⟨j,E.pivot j⟩))) := by
  rw [outerTranslate, component_translate]
  unfold translate
  rw [← mul_assoc, ← map_mul]
  congr 2
  funext l
  exact congrArg (fun z : rootsOfUnity n F => z.val)
    (mul_div_cancel (b.val (D.part (E.e ⟨j,E.pivot j⟩))) (b.val (D.part (E.e ⟨j,l⟩)))).symm

/-- An outer sum of products separates into a product of inner sums for a
complementary grouping, provided each factor is invariant under its diagonal scalars. -/
theorem Complementary.outer_sum [NeZero n] (h : D.Complementary E) (x : B.Levi F)
    (f : ∀ j, (E.P j).Levi F → ℂ)
    (hf : ∀ j y (z : rootsOfUnity n F), f j (translate (E.P j) y (fun _ => z)) = f j y) :
    ∑' b : D.Outer n F, ∏ j, f j (E.component (D.outerTranslate x b) j) =
      ∏ j, ∑' a : relativeRoots (E.P j) (E.pivot j) n F,
        f j (translate (E.P j) (E.component x j) a.val) := by
  let : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
  let g := fun j (a : relativeRoots (E.P j) (E.pivot j) n F) =>
    f j (translate (E.P j) (E.component x j) a.val)
  calc
    _ = ∑' b : D.Outer n F, ∏ j, g j (h.rootEquiv n F b j) := by
      apply tsum_congr
      intro b
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [component_outerTranslate, hf]
      rfl
    _ = ∑' a : E.Inner n F, ∏ j, g j (a j) := (h.rootEquiv n F).tsum_eq (fun a => ∏ j, g j (a j))
    _ = _ := by
      simp only [tsum_fintype]
      exact (Fintype.prod_sum g).symm

end Langlands.KazhdanPatterson.KPLeviClass.Grouping
