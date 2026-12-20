import Langlands.Geometry.Perverse.PerverseOrthogonality
import Langlands.Geometry.Perverse.ArithmeticVanishingProof
import Langlands.Geometry.Perverse.GeometricTruncationProof

/-! # Detecting vanishing with a truncated cone -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open CategoryTheory.Pretriangulated AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

section

variable {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    (t : TStructure C) (s : TStructure D)

private lemma isIso_truncated_cone (n : ℤ) (T : Triangle C) (ht : T ∈ distTriang C)
    (h₁ : t.IsLE T.obj₁ n) (h₂ : t.IsGE T.obj₂ n) (hz : T.mor₁ = 0) :
    IsIso (T.mor₂ ≫ (t.truncGEπ n).app T.obj₃) := by
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ T ht (𝟙 _) (by rw [hz, zero_comp])
  let g := T.mor₂ ≫ (t.truncGEπ n).app T.obj₃
  have hg : g ≫ t.descTruncGE r n = 𝟙 _ := by
    unfold g
    rw [Category.assoc, t.π_descTruncGE, ← hr]
  refine ⟨⟨t.descTruncGE r n, hg, t.from_truncGE_obj_ext ?_⟩⟩
  rw [Category.comp_id]
  apply sub_eq_zero.mp
  obtain ⟨d, hd⟩ := Triangle.yoneda_exact₃ T ht
    ((t.truncGEπ n).app T.obj₃ ≫ t.descTruncGE r n ≫ g - (t.truncGEπ n).app T.obj₃) (by
      rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc]
      change (g ≫ t.descTruncGE r n) ≫ g - g = 0
      rw [hg, Category.id_comp, sub_self])
  rw [hd, t.zero_of_isLE_of_isGE d (n - 1) n (by omega)
    (t.isLE_shift _ n 1 (n - 1) (by omega)) inferInstance, comp_zero]

lemma eq_zero_of_map_eq_zero_at_cut (P : C ⥤ D) [P.CommShift ℤ] [P.IsTriangulated]
    [P.ReflectsIsomorphisms] (n : ℤ) (e : t.truncGE n ⋙ P ≅ P ⋙ s.truncGE n)
    (he : ∀ L, P.map ((t.truncGEπ n).app L) ≫ e.hom.app L = (s.truncGEπ n).app (P.obj L))
    {K M : C} (hK : s.IsLE (P.obj K) n) (hM : s.IsGE (P.obj M) n)
    (f : K ⟶ M) (hf : P.map f = 0) : f = 0 := by
  obtain ⟨L, g, d, ht⟩ := distinguished_cocone_triangle f
  let u := g ≫ (t.truncGEπ n).app L
  have h : IsIso (P.map u ≫ e.hom.app L) := by
    unfold u
    rw [P.map_comp, Category.assoc, he]
    exact isIso_truncated_cone s n _ (P.map_distinguished _ ht) hK hM hf
  have : IsIso (P.map u) := IsIso.of_isIso_comp_right (P.map u) (e.hom.app L)
  have := isIso_of_reflects_iso u P
  rw [← cancel_mono u, zero_comp]
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ ht
  unfold u
  rw [← Category.assoc, hfg, zero_comp]

private lemma vanishing_extremes [IsTriangulated C] (n : ℤ) {K M : C}
    (hK : t.IsLE K n) (hM : t.IsGE M n)
    (h : ∀ f : K ⟶ M, f = 0) :
    (∀ f : (t.truncGE n).obj K ⟶ M, f = 0) ∧
    (∀ f : K ⟶ (t.truncLE n).obj M, f = 0) ∧
    (∀ f : (t.truncGE n).obj K ⟶ (t.truncLE n).obj M, f = 0) := by
  have h' (f : K ⟶ (t.truncLE n).obj M) : f = 0 :=
    t.to_truncLE_obj_ext (by rw [zero_comp]; exact h _)
  exact ⟨fun f ↦ t.from_truncGE_obj_ext (by rw [comp_zero]; exact h _), h',
    fun f ↦ t.from_truncGE_obj_ext (by rw [comp_zero]; exact h' _)⟩

end

attribute [local instance 30000] adicDerived

theorem perverseOrthogonality : PerverseOrthogonalityStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have : TopologicalSpace.NoetherianSpace X.hom.geometricFiber :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (geometricFiberOver X).left)
  let Y := geometricFiberOver X
  let P := pull ℓ X.hom.geometricFiberProj
  let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  let h' := hasMiddleCut (AlgebraicClosure k)
    (.inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩) ℓ Fact.out Y.left Y.hom 0
  let t := middleTStructure ℓ X.left h
  let s := middleTStructure ℓ Y.left h'
  intro _ _ _ n K M hK hM
  have : P.ReflectsIsomorphisms := (geometricBounds k ℓ X).1
  obtain ⟨e, he⟩ := (geometricTruncation k ℓ X n).2.1
  have hk : s.IsLE (P.obj K) n := ⟨(((geometricBounds k ℓ X).2 K).2 n).1.mp hK.le⟩
  have hm : s.IsGE (P.obj M) n := ⟨(((geometricBounds k ℓ X).2 M).2 n).2.mp hM.ge⟩
  have detect := eq_zero_of_map_eq_zero_at_cut t s P n e he hk hm
  refine ⟨fun f ↦ ⟨detect f, fun hf ↦ by rw [hf, P.map_zero]⟩, fun ι v w a b hv ↦ ?_⟩
  have hv' := (arithmeticVanishing k ℓ X).2.2 ι v w K M 0 a b (by simpa using hv)
  have vanish (f : K ⟶ M) : f = 0 := by
    let z := (shiftFunctorZero _ ℤ).app M
    have hf := hv' (f ≫ z.inv)
    apply detect f
    rw [← cancel_mono (P.map z.inv), zero_comp, ← P.map_comp]
    exact hf
  exact ⟨vanish, vanishing_extremes t n hK hM vanish⟩

end Langlands.Geometry.Perverse
