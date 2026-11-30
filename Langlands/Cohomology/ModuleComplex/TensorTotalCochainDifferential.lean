import Langlands.Cohomology.ModuleComplex.TensorTotalCochainCoordinates

/-! # Generators and the differential of a tensor of two totals -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1024
set_option maxHeartbeats 750000

namespace Langlands.Cohomology.ModuleComplex

local notation "up" => ComplexShape.up ℕ

variable {R : Type u} [CommRing R]
  (K L : HomologicalComplex₂ (ModuleCat.{u} R) up up)

/-- The tensor of the two total complexes, with the cochain tensor signs. -/
abbrev tensorOfTotals :=
  mapBifunctor (K.total up) (L.total up) (curriedTensor (ModuleCat.{u} R)) up

/-- Include the pure tensor of two bidegree elements in the tensor of the totals. -/
abbrev tensorTotalInclusion (p q a b n : ℕ) (h : p + a + (q + b) = n)
    (x : (K.X p).X a) (y : (L.X q).X b) : (tensorOfTotals K L).X n :=
  ιMapBifunctor (K.total up) (L.total up) (curriedTensor (ModuleCat.{u} R)) up (p + a) (q + b) n h
    (K.ιTotal up p a (p + a) rfl x ⊗ₜ[R] L.ιTotal up q b (q + b) rfl y)

private lemma tensorTotalInclusion_reindex (p q a b n i j : ℕ)
    (hi : p + a = i) (hj : q + b = j) (hn : i + j = n)
    (x : (K.X p).X a) (y : (L.X q).X b) :
    ιMapBifunctor (K.total up) (L.total up) (curriedTensor (ModuleCat.{u} R)) up i j n hn
      (K.ιTotal up p a i hi x ⊗ₜ[R] L.ιTotal up q b j hj y) =
      tensorTotalInclusion K L p q a b n (by omega) x y := by
  subst i
  subst j
  rfl

/-- Maps out of a term of the tensor of the totals agree when they
agree on the included pure tensors of each pair of bidegrees. -/
lemma tensorOfTotals_hom_ext (n : ℕ) {M : ModuleCat.{u} R}
    {f g : (tensorOfTotals K L).X n ⟶ M}
    (h : ∀ p q a b (hn : p + a + (q + b) = n) (x : (K.X p).X a) (y : (L.X q).X b),
      f (tensorTotalInclusion K L p q a b n hn x y) =
        g (tensorTotalInclusion K L p q a b n hn x y)) : f = g := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  let I := ιMapBifunctor (K.total up) (L.total up) (curriedTensor (ModuleCat.{u} R)) up i j n hij
  let F := TensorProduct.curry (I ≫ f).hom
  let G := TensorProduct.curry (I ≫ g).hom
  apply ModuleCat.hom_ext
  apply TensorProduct.curry_injective
  have hFG : ModuleCat.ofHom F = ModuleCat.ofHom G := by
    apply HomologicalComplex₂.total.hom_ext
    intro p a hi
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let x' := K.ιTotal up p a i hi x
    have he : ModuleCat.ofHom (F x') = ModuleCat.ofHom (G x') := by
      apply HomologicalComplex₂.total.hom_ext
      intro q b hj
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      change f (I (x' ⊗ₜ[R] L.ιTotal up q b j hj y)) = g (I (x' ⊗ₜ[R] L.ιTotal up q b j hj y))
      erw [tensorTotalInclusion_reindex K L p q a b n i j hi hj hij x y]
      exact h p q a b _ x y
    exact congrArg ModuleCat.Hom.hom he
  exact congrArg ModuleCat.Hom.hom hFG

private lemma total_d_apply_ι (p q n : ℕ) (h : p + q = n) (x : (K.X p).X q) :
    (K.total up).d n (n + 1) (K.ιTotal up p q n h x) =
      K.ιTotal up (p + 1) q (n + 1) (by change p + 1 + q = n + 1; omega)
        ((K.d p (p + 1)).f q x) +
      (-1 : R) ^ p • K.ιTotal up p (q + 1) (n + 1) (by change p + (q + 1) = n + 1; omega)
        ((K.X p).d q (q + 1) x) := by
  have he := ConcreteCategory.congr_hom (ιTotal_d_cochain K n ⟨(p, q), h⟩) x
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_add, ModuleCat.hom_zsmul,
    LinearMap.add_apply, LinearMap.smul_apply] at he
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one] at he
  exact he

private lemma tensorOuter_d_apply {A D : CochainComplex (ModuleCat.{u} R) ℕ}
    (i j n : ℕ) (h : i + j = n) (x : A.X i) (y : D.X j) :
    (mapBifunctor A D (curriedTensor (ModuleCat.{u} R)) up).d n (n + 1)
        (ιMapBifunctor A D (curriedTensor (ModuleCat.{u} R)) up i j n h (x ⊗ₜ[R] y)) =
      ιMapBifunctor A D (curriedTensor (ModuleCat.{u} R)) up (i + 1) j (n + 1)
        (by change i + 1 + j = n + 1; omega) (A.d i (i + 1) x ⊗ₜ[R] y) +
      (-1 : R) ^ i • ιMapBifunctor A D (curriedTensor (ModuleCat.{u} R)) up i (j + 1) (n + 1)
        (by change i + (j + 1) = n + 1; omega) (x ⊗ₜ[R] D.d j (j + 1) y) := by
  let T := (((curriedTensor (ModuleCat.{u} R)).mapBifunctorHomologicalComplex up up).obj A).obj D
  exact total_d_apply_ι T i j n h (x ⊗ₜ[R] y)

/-- The differential on the included pure tensor has four terms, one
for each of the two directions in each factor. -/
lemma tensorTotalInclusion_d (p q a b n : ℕ) (h : p + a + (q + b) = n)
    (x : (K.X p).X a) (y : (L.X q).X b) :
    (tensorOfTotals K L).d n (n + 1) (tensorTotalInclusion K L p q a b n h x y) =
      tensorTotalInclusion K L (p + 1) q a b (n + 1) (by omega) ((K.d p (p + 1)).f a x) y +
      (-1 : R) ^ p • tensorTotalInclusion K L p q (a + 1) b (n + 1) (by omega) ((K.X p).d a (a + 1) x) y +
      (-1 : R) ^ (p + a) • tensorTotalInclusion K L p (q + 1) a b (n + 1) (by omega) x
        ((L.d q (q + 1)).f b y) +
      (-1 : R) ^ (p + a + q) • tensorTotalInclusion K L p q a (b + 1) (n + 1) (by omega) x
        ((L.X q).d b (b + 1) y) := by
  unfold tensorTotalInclusion
  rw [tensorOuter_d_apply (p + a) (q + b) n h, total_d_apply_ι K p a (p + a) rfl,
    total_d_apply_ι L q b (q + b) rfl, TensorProduct.add_tmul, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_add, map_add, map_smul, map_smul,
    smul_add, smul_smul, ← pow_add]
  change _ = tensorTotalInclusion K L (p + 1) q a b _ _ _ _ + _ + _ + _
  erw [tensorTotalInclusion_reindex K L (p + 1) q a b (n + 1) (p + a + 1) (q + b)
    (by omega) rfl (by omega),
    tensorTotalInclusion_reindex K L p q (a + 1) b (n + 1) (p + a + 1) (q + b)
      rfl rfl (by omega),
    tensorTotalInclusion_reindex K L p (q + 1) a b (n + 1) (p + a) (q + b + 1)
      rfl (by omega) (by omega),
    tensorTotalInclusion_reindex K L p q a (b + 1) (n + 1) (p + a) (q + b + 1)
      rfl rfl (by omega)]
  abel

end Langlands.Cohomology.ModuleComplex
