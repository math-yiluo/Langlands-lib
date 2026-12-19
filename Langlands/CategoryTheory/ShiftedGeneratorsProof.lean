import Langlands.CategoryTheory.ShiftedGenerators
import Langlands.CategoryTheory.ShiftedEndProof

/-! # Expansions over shifted endomorphisms by adjunction -/

noncomputable section

universe u v u' v' w

open CategoryTheory
open scoped DirectSum

namespace Langlands.CategoryTheory
namespace ShiftedGenerators

section Total

variable {M N : ℤ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]

lemma coordinate (d : ℤ) (T : (⨁ i, M i) →+ ⨁ i, N i) (t : ∀ n, M (n - d) →+ N n)
    (h : ∀ n x, T (DirectSum.of M (n - d) x) = DirectSum.of N n (t n x))
    (x : ⨁ i, M i) (n : ℤ) : T x n = t n (x (n - d)) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, DirectSum.zero_apply]
  | of i x =>
    obtain ⟨m, rfl⟩ : ∃ m, m - d = i := ⟨i + d, add_sub_cancel_right _ _⟩
    rw [h]
    by_cases hmn : n = m
    · subst m
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hmn, DirectSum.of_eq_of_ne _ _ _
        (show n - d ≠ m - d from fun he => hmn (sub_left_inj.mp he)), map_zero]
  | add x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy]

lemma total {I : Type*} [Fintype I] (d : I → ℤ) (T : I → (⨁ i, M i) →+ ⨁ i, N i)
    (t : ∀ j n, M (n - d j) →+ N n)
    (h : ∀ j n x, T j (DirectSum.of M (n - d j) x) = DirectSum.of N n (t j n x))
    (hb : ∀ n, Function.Bijective (fun y : ∀ j, M (n - d j) => ∑ j, t j n (y j))) :
    Function.Bijective (fun y : I → ⨁ i, M i => ∑ j, T j (y j)) := by
  constructor
  · intro x y he
    have hn (n : ℤ) : (fun j => x j (n - d j)) = fun j => y j (n - d j) := by
      apply (hb n).injective
      have he' := congrArg (fun z : ⨁ i, N i => z n) he
      simpa only [DirectSum.sum_apply, coordinate _ _ _ (h _)] using he'
    funext j
    apply DirectSum.ext
    intro m
    obtain ⟨n, rfl⟩ : ∃ n, n - d j = m := ⟨m + d j, add_sub_cancel_right _ _⟩
    exact congrFun (hn n) j
  · intro z
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of n z =>
      obtain ⟨x, hx⟩ := (hb n).surjective z
      refine ⟨fun j => DirectSum.of M (n - d j) (x j), ?_⟩
      simpa only [h, map_sum] using congrArg (DirectSum.of N n) hx
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]⟩

end Total

section Split

variable {C : Type*} [Category* C] [Preadditive C] {I : Type*} [Fintype I]
  {P : I → C} {A Q : C}

lemma split (s : ∀ j, P j ⟶ Q) (p : ∀ j, Q ⟶ P j)
    (ht : (∑ j, p j ≫ s j) = 𝟙 Q) (hi : ∀ j, s j ≫ p j = 𝟙 (P j))
    (hz : ∀ j k, j ≠ k → s j ≫ p k = 0) :
    Function.Bijective (fun x : ∀ j, A ⟶ P j => ∑ j, x j ≫ s j) := by
  have left (x : ∀ j, A ⟶ P j) (k : I) : (∑ j, x j ≫ s j) ≫ p k = x k := by
    rw [Preadditive.sum_comp, Finset.sum_eq_single k]
    · rw [Category.assoc, hi, Category.comp_id]
    · intro j _ hj
      rw [Category.assoc, hz _ _ hj, Limits.comp_zero]
    · simp
  constructor
  · intro x y h
    funext k
    exact (left x k).symm.trans ((congrArg (· ≫ p k) h).trans (left y k))
  · intro f
    exact ⟨fun j => f ≫ p j, by simp only [Category.assoc, ← Preadditive.comp_sum, ht,
      Category.comp_id]⟩

end Split

section Shift

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  {A P : C} {B : D} (F : C ⥤ D) [F.CommShift ℤ] (e : F.obj A ≅ B)

/-- Shift a class to the source using the shift adjunction. -/
def down (n : ℤ) : ShiftedHom A P n ≃ (A⟦-n⟧ ⟶ P) :=
  ((shiftEquiv' C (-n) n (neg_add_cancel n)).toAdjunction.homEquiv _ _).symm

lemma down_apply (n : ℤ) (x : ShiftedHom A P n) :
    down n x = x⟦-n⟧' ≫ (shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).hom.app P := rfl

lemma down_map (n : ℤ) (x : ShiftedHom A P n) (t : F.obj P ⟶ B) :
    (F.commShiftIso (-n)).hom.app A ≫ e.hom⟦-n⟧' ≫
        down n (e.inv ≫ x.map F ≫ t⟦n⟧') = F.map (down n x) ≫ t := by
  have ht : t⟦n⟧'⟦-n⟧' ≫ (shiftFunctorCompIsoId D n (-n) (add_neg_cancel n)).hom.app B =
      (shiftFunctorCompIsoId D n (-n) (add_neg_cancel n)).hom.app (F.obj P) ≫ t :=
    (shiftFunctorCompIsoId D n (-n) (add_neg_cancel n)).hom.naturality t
  simp only [down_apply, ShiftedHom.map, Functor.map_comp, Category.assoc, ht,
    F.map_shiftFunctorCompIsoId_hom_app, F.commShiftIso_hom_naturality_assoc]
  rw [← (shiftFunctor D (-n)).map_comp_assoc, Iso.hom_inv_id, (shiftFunctor D (-n)).map_id,
    Category.id_comp]

/-- In degree `n`, move the source to the left of the adjunction. -/
def transpose {G : D ⥤ C} (adj : F ⊣ G) (n : ℤ) : ShiftedHom B B n ≃ (A⟦-n⟧ ⟶ G.obj B) :=
  let b := (F.commShiftIso (-n)).app A ≪≫ (shiftFunctor _ (-n)).mapIso e
  (down n).trans ((b.symm.homCongr (Iso.refl B)).trans (adj.homEquiv _ _))

lemma transpose_apply {G : D ⥤ C} (adj : F ⊣ G) (n : ℤ) (x : ShiftedHom B B n) :
    transpose F e adj n x = adj.homEquiv _ _ ((F.commShiftIso (-n)).hom.app A ≫
      e.hom⟦-n⟧' ≫ down n x) := by
  change adj.homEquiv _ _ (((F.commShiftIso (-n)).hom.app A ≫ e.hom⟦-n⟧') ≫
    down n x ≫ 𝟙 _) = _
  rw [Category.comp_id, Category.assoc]

/-- A coefficient in degree `k` is equivalently a map to the inverse shift `P`. -/
def coefficient {d k n : ℤ} (a : A ≅ P⟦d⟧) (h : d + k = n) :
    ShiftedHom A A k ≃ (A⟦-n⟧ ⟶ P) :=
  let b := (shiftFunctor C k).mapIso a ≪≫ (shiftFunctorAdd' C d k n h).symm.app P
  ((Iso.refl A).homCongr b).trans (down n)

lemma coefficient_apply {d k n : ℤ} (a : A ≅ P⟦d⟧) (h : d + k = n) (x : ShiftedHom A A k) :
    coefficient a h x = down n (x.comp a.hom h) := by
  change down n (𝟙 _ ≫ x ≫ a.hom⟦k⟧' ≫ (shiftFunctorAdd' C d k n h).inv.app P) = _
  rw [Category.id_comp]
  rfl

end Shift

section Expansion

open ShiftedEnd

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ] [∀ i : ℤ, (shiftFunctor C i).Additive]
  [∀ i : ℤ, (shiftFunctor D i).Additive] {A P : C} {B : D}
  (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] (e : F.obj A ≅ B)
  {G : D ⥤ C} (adj : F ⊣ G)

/-- Multiply a pulled back coefficient by one homogeneous generator on the left. -/
def term {d : ℤ} (a : A ≅ P⟦d⟧) (s : P ⟶ G.obj B) (n : ℤ) :
    ShiftedHom A A (n - d) →+ ShiftedHom B B n where
  toFun x := (onDegree F e _ x).comp
    (generator F e a ((adj.homEquiv _ _).symm s)) (add_sub_cancel _ _)
  map_zero' := by rw [map_zero, ShiftedHom.zero_comp]
  map_add' x y := by rw [map_add, ShiftedHom.add_comp]

omit [∀ i : ℤ, (shiftFunctor C i).Additive] [∀ i : ℤ, (shiftFunctor D i).Additive] in
lemma term_eq {d : ℤ} (a : A ≅ P⟦d⟧) (s : P ⟶ G.obj B) (n : ℤ)
    (x : ShiftedHom A A (n - d)) :
    term F e adj a s n x =
      e.inv ≫ (x.comp a.hom (add_sub_cancel _ _)).map F ≫
        ((adj.homEquiv _ _).symm s)⟦n⟧' := by
  let t := (adj.homEquiv _ _).symm s
  change ShiftedHom.comp (e.inv ≫ x.map F ≫ e.hom⟦n - d⟧')
    (generator F e a t) (add_sub_cancel _ _) = _
  rw [ShiftedHom.map_comp]
  simp only [generator, ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [← (shiftFunctor D (n - d)).map_comp_assoc, Iso.hom_inv_id,
    (shiftFunctor D (n - d)).map_id, Category.id_comp,
    ← (shiftFunctorAdd' D d (n - d) n (add_sub_cancel _ _)).inv.naturality t]
  rfl

omit [∀ i : ℤ, (shiftFunctor C i).Additive] [∀ i : ℤ, (shiftFunctor D i).Additive] in
lemma transpose_term {d : ℤ} (a : A ≅ P⟦d⟧) (s : P ⟶ G.obj B) (n : ℤ)
    (x : ShiftedHom A A (n - d)) :
    transpose F e adj n (term F e adj a s n x) =
      coefficient a (add_sub_cancel d n) x ≫ s := by
  rw [term_eq, transpose_apply, down_map, Adjunction.homEquiv_naturality_left,
    Equiv.apply_symm_apply, coefficient_apply]

omit [∀ i : ℤ, (shiftFunctor C i).Additive] in
lemma transpose_sum {I : Type*} [Fintype I] (n : ℤ) (x : I → ShiftedHom B B n) :
    transpose F e adj n (∑ j, x j) = ∑ j, transpose F e adj n (x j) := by
  simp only [transpose_apply, down_apply, Functor.map_sum, Preadditive.sum_comp,
    Preadditive.comp_sum, ← Adjunction.homAddEquiv_apply, map_sum]

variable {I : Type*} [Fintype I] (P' : I → C) (d : I → ℤ) (a : ∀ j, A ≅ (P' j)⟦d j⟧)
  (s : ∀ j, P' j ⟶ G.obj B) (p : ∀ j, G.obj B ⟶ P' j)
  (ht : (∑ j, p j ≫ s j) = 𝟙 (G.obj B)) (hi : ∀ j, s j ≫ p j = 𝟙 _)
  (hz : ∀ j k, j ≠ k → s j ≫ p k = 0)

omit [∀ i : ℤ, (shiftFunctor C i).Additive] in
include ht hi hz in
lemma degree (n : ℤ) : Function.Bijective
    (fun x : ∀ j, ShiftedHom A A (n - d j) => ∑ j, term F e adj (a j) (s j) n (x j)) := by
  let c := Equiv.piCongrRight fun j => coefficient (a j) (add_sub_cancel (d j) n)
  let f := fun y : ∀ j, A⟦-n⟧ ⟶ P' j => ∑ j, y j ≫ s j
  have hf : Function.Bijective f := split s p ht hi hz
  have he : (fun x : ∀ j, ShiftedHom A A (n - d j) =>
      ∑ j, term F e adj (a j) (s j) n (x j)) =
      (transpose F e adj n).symm ∘ f ∘ c := by
    funext x
    apply (transpose F e adj n).injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply, transpose_sum, transpose_term]
    rfl
  rw [he]
  exact (transpose F e adj n).symm.bijective.comp (hf.comp c.bijective)

lemma incl_comp {d k n : ℤ} (x : ShiftedHom B B d) (y : ShiftedHom B B k) (h : d + k = n) :
    incl B d x * incl B k y = incl B n (y.comp x h) := by
  subst n
  exact incl_mul _ _ x y

end Expansion

end ShiftedGenerators

open ShiftedEnd ShiftedGenerators

theorem shiftedGenerators : ShiftedGeneratorsStatement.{u,v,u',v',w} := by
  intro C _ _ _ _ A D _ _ _ _ B F _ _ G adj e I _ P d a s p ht hi hz
  let b (j : I) := generator F e (a j) ((adj.homEquiv _ _).symm (s j))
  let T (j : I) : ShiftedEnd A →+ ShiftedEnd B :=
    (AddMonoidHom.mulLeft (incl B (d j) (b j))).comp (ShiftedEnd.map F e).toAddMonoidHom
  refine total d T (fun j => term F e adj (a j) (s j)) ?_
    (degree F e adj P d a s p ht hi hz)
  intro j n x
  change incl B (d j) (b j) * ShiftedEnd.map F e (incl A (n - d j) x) =
    incl B n (term F e adj (a j) (s j) n x)
  rw [map_incl, incl_comp _ _ (add_sub_cancel _ _)]
  rfl

end Langlands.CategoryTheory
