import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # The complement of a monomial ideal on an étale chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Langlands.AlgebraicGeometry

private theorem not_mem_support_prod_pow {X : Scheme} {ι : Type*}
    (D : ι → X.IdealSheafData) (a : ι → ℕ) (s : Finset ι) (x : X) :
    x ∉ (∏ i ∈ s, D i ^ a i : X.IdealSheafData).support ↔
      ∀ i ∈ s, a i ≠ 0 → x ∉ (D i).support := by
  classical
  change x ∉ ((∏ i ∈ s, D i ^ a i : X.IdealSheafData).support : Set X) ↔ _
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hp : x ∉ ((D i ^ a i).support : Set X) ↔ a i ≠ 0 → x ∉ (D i).support := by
      by_cases ha : a i = 0
      · simp [ha]
      · rw [Scheme.IdealSheafData.support_pow _ _ ha]
        simp [ha]
    rw [Finset.prod_insert hi, Scheme.IdealSheafData.support_mul, Closeds.coe_sup,
      Set.mem_union, not_or, hp, ih, Finset.forall_mem_insert]

private theorem mem_basicOpen_prod {X : Scheme} {ι : Type*} (v : ι → Γ(X, ⊤))
    (s : Finset ι) (x : X) :
    x ∈ X.basicOpen (∏ i ∈ s, v i) ↔ ∀ i ∈ s, x ∈ X.basicOpen (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.basicOpen_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Scheme.basicOpen_mul, Opens.mem_inf, ih, Finset.forall_mem_insert]

/-- On an affine chart where the components through a point are coordinate hyperplanes and
all other components are absent, the complement of the product support is the basic open of
the product of the coordinates with positive multiplicity. -/
abbrev MonomialSupportComplementStatement (X : Scheme) (ι : Type*) [Fintype ι] : Prop :=
  ∀ (D : ι → X.IdealSheafData) (a : ι → ℕ) (x₀ : X) (W : X.affineOpens)
    {n : ℕ} (v : Fin n → Γ(X, W.1)) (c : {i : ι // x₀ ∈ (D i).support} → Fin n)
    (_ : ∀ i, (D i.1).ideal W = Ideal.span {v (c i)})
    (_ : ∀ i, x₀ ∉ (D i).support → (D i).comap W.1.ι = ⊤),
    let B : X.Opens := ⟨((∏ i, D i ^ a i : X.IdealSheafData).support : Set X)ᶜ,
      (∏ i, D i ^ a i : X.IdealSheafData).support.isClosed.isOpen_compl⟩
    ∃ s : Finset (Fin n),
      W.1.ι ⁻¹ᵁ B =
        W.1.toScheme.basicOpen (∏ j ∈ s, W.1.topIso.inv (v j))

theorem preimage_complement_support_eq_basicOpen {X : Scheme} {ι : Type*} [Fintype ι] :
    MonomialSupportComplementStatement X ι := by
  classical
  intro D a x₀ W n v c hprincipal haway B
  let s := (Finset.univ.filter fun i : {i : ι // x₀ ∈ (D i).support} ↦ a i.1 ≠ 0).image c
  refine ⟨s, ?_⟩
  ext y
  change W.1.ι y ∉ (∏ i, D i ^ a i : X.IdealSheafData).support ↔
    y ∈ W.1.toScheme.basicOpen (∏ j ∈ s, W.1.topIso.inv (v j))
  have hcoord (i : {i : ι // x₀ ∈ (D i).support}) :
      W.1.ι y ∉ (D i.1).support ↔ y ∈ W.1.toScheme.basicOpen (W.1.topIso.inv (v (c i))) := by
    have hy : W.1.ι y ∈ W.1 := y.2
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := W) hy, hprincipal,
      Scheme.zeroLocus_span, Scheme.zeroLocus_singleton, Set.mem_compl_iff, not_not,
      ← W.1.ι_image_basicOpen_topIso_inv]
    exact Scheme.Hom.apply_mem_image_iff W.1.ι
  rw [not_mem_support_prod_pow, mem_basicOpen_prod]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact (hcoord i).mp (h i.1 (Finset.mem_filter.mp hi).2)
  · intro h i hi
    by_cases hxi : x₀ ∈ (D i).support
    · let j : {i : ι // x₀ ∈ (D i).support} := ⟨i, hxi⟩
      have hj : c j ∈ s := Finset.mem_image.mpr ⟨j, by simp [j, hi], rfl⟩
      exact (hcoord j).mpr (h _ hj)
    · change y ∉ (D i).support.preimage W.1.ι.continuous
      rw [← Scheme.IdealSheafData.support_comap, haway i hxi, Scheme.IdealSheafData.support_top]
      exact fun hy ↦ hy

/-- The affine-space morphism in global sections agrees with the affine-space morphism in
sections on an open subset after identifying affine space with the polynomial spectrum. -/
theorem homOfVector_comp_specIso {k : Type} [CommRing k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) {n : ℕ} (W : X.Opens) (v : Fin n → Γ(X, W)) :
    letI : Algebra k Γ(X, W) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ W le_top).hom.toAlgebra
    AffineSpace.homOfVector (W.ι ≫ f) (W.topIso.inv ∘ v) ≫ (AffineSpace.SpecIso (Fin n) (.of k)).hom =
      W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) v).toRingHom) := by
  let _ : Algebra k Γ(X, W) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ W le_top).hom.toAlgebra
  let φ : CommRingCat.of (MvPolynomial (Fin n) k) ⟶ Γ(X, W) :=
    CommRingCat.ofHom (MvPolynomial.aeval (R := k) v).toRingHom
  change _ = W.toSpecΓ ≫ Spec.map φ
  apply (cancel_mono (AffineSpace.SpecIso (Fin n) (.of k)).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply AffineSpace.hom_ext
  · have hC : CommRingCat.ofHom MvPolynomial.C ≫ φ =
        (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ W le_top := by
      ext a
      exact MvPolynomial.aeval_C _ _
    have hApp : f.appLE ⊤ W le_top = f.appTop ≫ X.presheaf.map (homOfLE le_top).op := rfl
    rw [AffineSpace.homOfVector_over, Category.assoc, Category.assoc,
      AffineSpace.SpecIso_inv_over, ← Spec.map_comp, hC, hApp, Spec.map_comp, Spec.map_comp]
    simp only [Category.assoc, W.toSpecΓ_SpecMap_presheaf_map_top_assoc,
      ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  · intro i
    have hφ : (Scheme.ΓSpecIso _).inv ≫ (Spec.map φ).appTop ≫ W.toSpecΓ.appTop =
        φ ≫ W.topIso.inv := by
      rw [← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.Opens.toSpecΓ_appTop,
        Iso.inv_hom_id_assoc]
    simp only [AffineSpace.homOfVector_appTop_coord, Function.comp_apply,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [AffineSpace.SpecIso_inv_appTop_coord (.of k) i]
    change W.topIso.inv (v i) = ((Scheme.ΓSpecIso _).inv ≫ (Spec.map φ).appTop ≫
      W.toSpecΓ.appTop) (MvPolynomial.X i)
    rw [hφ]
    change W.topIso.inv (v i) = W.topIso.inv (MvPolynomial.aeval (R := k) v (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X]

end Langlands.AlgebraicGeometry
