import Langlands.Correspondence.Laumon.DerivedPullbackCoherence
import Langlands.Correspondence.Laumon.NearbyCyclesGaloisCoherence
import Langlands.Correspondence.Laumon.IsolatedNearbyCycles

/-!
# Coherence of derived pullbacks along squares of strict charts with Galois automorphisms

Pullbacks of an input along a commutative square of strict charts and Galois automorphisms:
coherence of the transported composition isomorphisms of derived pullbacks
(`compOfEq_input_galois`), the commutation of the maps of charts with the Galois automorphisms,
and an abstract diagram chase (`action_chase`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct

attribute [-instance] CategoryTheory.Mod.instPreadditive


namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing



variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Coherence

variable {Y₁ Y₂ Z₁ Z₂ : Scheme.{u}}

/-- Two transported composition isomorphisms of the same factorization differ by `eqToHom`. -/
theorem leftDerivedUpperStarCompOfEq_hom_app_comp_inv_app {p : Y₁ ⟶ Y₂} {r : Y₂ ⟶ Z₂}
    {a b : Y₁ ⟶ Z₂} (ha : p ≫ r = a) (hb : p ≫ r = b)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z₂) Ab.{u + 1})
      (condensedRingObj Λ Z₂))) :
    (leftDerivedUpperStarCompOfEq Λ ha).hom.app K ≫ (leftDerivedUpperStarCompOfEq Λ hb).inv.app K =
      eqToHom (by rw [← ha, ← hb]) := by
  subst ha hb
  simp

/-- **Coherence of the identifications of pullbacks of an input along a square of charts with
automorphisms.** For `s : Y₁ ⟶ Y₂` over `v : Z₁ ⟶ Z₂` (`eu : s ≫ p₂ = p₁ ≫ v`) and endomorphisms
`g₁`, `g₂` over the identities of `Z₁`, `Z₂` with `g₁ ≫ s = l = s ≫ g₂`, the two identifications
`L(l)^* Lp₂^* B ⟶ Lp₁^* Lv^* B` through `Lg₁^*` and through `Ls^*` agree. -/
theorem compOfEq_input_galois {g₁ : Y₁ ⟶ Y₁} {s : Y₁ ⟶ Y₂} {g₂ : Y₂ ⟶ Y₂} {l : Y₁ ⟶ Y₂}
    {p₁ : Y₁ ⟶ Z₁} {p₂ : Y₂ ⟶ Z₂} {v : Z₁ ⟶ Z₂} (eB : g₁ ≫ s = l) (eA : s ≫ g₂ = l)
    (e₁ : g₁ ≫ p₁ = p₁) (e₂ : g₂ ≫ p₂ = p₂) (eu : s ≫ p₂ = p₁ ≫ v)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z₂) Ab.{u + 1})
      (condensedRingObj Λ Z₂))) :
    (leftDerivedUpperStarCompOfEq Λ eB).hom.app (L((p₂)^*⟦Λ⟧).obj B) ≫
        L((g₁)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ eu).inv.app B) ≫
        L((g₁)^*⟦Λ⟧).map ((leftDerivedUpperStarComp Λ p₁ v).hom.app B) ≫
        (leftDerivedUpperStarCompOfEq Λ e₁).inv.app (L((v)^*⟦Λ⟧).obj B) =
      (leftDerivedUpperStarCompOfEq Λ eA).hom.app (L((p₂)^*⟦Λ⟧).obj B) ≫
        L((s)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ e₂).inv.app B) ≫
        (leftDerivedUpperStarCompOfEq Λ eu).inv.app B ≫
        (leftDerivedUpperStarComp Λ p₁ v).hom.app B := by
  have h₂ : s ≫ p₂ = l ≫ p₂ := by rw [← eA, Category.assoc, e₂]
  have h₃ : g₁ ≫ (p₁ ≫ v) = l ≫ p₂ := by rw [← eB, Category.assoc, eu]
  have h₁ : p₁ ≫ v = l ≫ p₂ := by rw [← h₃, ← Category.assoc, e₁]
  have hR := leftDerivedUpperStarCompOfEq_inv_app_assoc Λ eA e₂ (rfl : l ≫ p₂ = l ≫ p₂) h₂ B
  have hL1 := leftDerivedUpperStarCompOfEq_inv_app_assoc Λ eB eu (rfl : l ≫ p₂ = l ≫ p₂) h₃ B
  have hL2 := leftDerivedUpperStarCompOfEq_hom_app_assoc Λ e₁ (rfl : p₁ ≫ v = p₁ ≫ v) h₁ h₃ B
  have hR' : (leftDerivedUpperStarCompOfEq Λ eA).hom.app (L((p₂)^*⟦Λ⟧).obj B) ≫
      L((s)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ e₂).inv.app B) =
      (leftDerivedUpperStarCompOfEq Λ (rfl : l ≫ p₂ = l ≫ p₂)).inv.app B ≫
        (leftDerivedUpperStarCompOfEq Λ h₂).hom.app B := by
    rw [← hR]
    simp only [Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj, Category.comp_id]
  have hL1' : (leftDerivedUpperStarCompOfEq Λ eB).hom.app (L((p₂)^*⟦Λ⟧).obj B) ≫
      L((g₁)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ eu).inv.app B) =
      (leftDerivedUpperStarCompOfEq Λ (rfl : l ≫ p₂ = l ≫ p₂)).inv.app B ≫
        (leftDerivedUpperStarCompOfEq Λ h₃).hom.app B := by
    rw [← hL1]
    simp only [Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj, Category.comp_id]
  have hL2' : (leftDerivedUpperStarCompOfEq Λ h₃).hom.app B ≫
      L((g₁)^*⟦Λ⟧).map ((leftDerivedUpperStarComp Λ p₁ v).hom.app B) ≫
        (leftDerivedUpperStarCompOfEq Λ e₁).inv.app (L((v)^*⟦Λ⟧).obj B) =
      (leftDerivedUpperStarCompOfEq Λ h₁).hom.app B := by
    rw [← Category.assoc]
    erw [← hL2]
    simp only [Category.assoc, Iso.hom_inv_id_app, Functor.comp_obj, Category.comp_id]
  have hE := leftDerivedUpperStarCompOfEq_hom_app_comp_inv_app Λ h₂ eu B
  have hL : (leftDerivedUpperStarCompOfEq Λ eB).hom.app (L((p₂)^*⟦Λ⟧).obj B) ≫
        L((g₁)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ eu).inv.app B) ≫
        L((g₁)^*⟦Λ⟧).map ((leftDerivedUpperStarComp Λ p₁ v).hom.app B) ≫
        (leftDerivedUpperStarCompOfEq Λ e₁).inv.app (L((v)^*⟦Λ⟧).obj B) =
      (leftDerivedUpperStarCompOfEq Λ (rfl : l ≫ p₂ = l ≫ p₂)).inv.app B ≫
        (leftDerivedUpperStarCompOfEq Λ h₁).hom.app B :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hL1').trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hL2')))
  have hRR : (leftDerivedUpperStarCompOfEq Λ eA).hom.app (L((p₂)^*⟦Λ⟧).obj B) ≫
        L((s)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ e₂).inv.app B) ≫
        (leftDerivedUpperStarCompOfEq Λ eu).inv.app B ≫
        (leftDerivedUpperStarComp Λ p₁ v).hom.app B =
      (leftDerivedUpperStarCompOfEq Λ (rfl : l ≫ p₂ = l ≫ p₂)).inv.app B ≫
        ((leftDerivedUpperStarCompOfEq Λ h₂).hom.app B ≫
          (leftDerivedUpperStarCompOfEq Λ eu).inv.app B) ≫
        (leftDerivedUpperStarComp Λ p₁ v).hom.app B :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hR').trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)))
  have hfin : (leftDerivedUpperStarCompOfEq Λ h₁).hom.app B =
      ((leftDerivedUpperStarCompOfEq Λ h₂).hom.app B ≫
          (leftDerivedUpperStarCompOfEq Λ eu).inv.app B) ≫
        (leftDerivedUpperStarComp Λ p₁ v).hom.app B :=
    (leftDerivedUpperStarCompOfEq_hom_app_eqToHom Λ h₁ B).trans
      (eq_whisker hE.symm ((leftDerivedUpperStarComp Λ p₁ v).hom.app B))
  exact hL.trans ((congrArg (_ ≫ ·) hfin).trans hRR.symm)

end Coherence

section GaloisSquares

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (u : X₁ ⟶ X₂) (hu : u ≫ f₂ = f₁) (σ : Gal(endGenericClosure k/endField k))
  (hσ : (strictRingGalois σ).comp ι = ι)

/-- The map of strict charts commutes with the Galois automorphisms. -/
theorem strictChartGalois_comp_strictChartMap :
    strictChartGalois f₁ σ hσ ≫ strictChartMap ι u hu =
      strictChartMap ι u hu ≫ strictChartGalois f₂ σ hσ := by
  apply pullback.hom_ext
  · simp [strictChartGalois, strictChartMap]
  · simp [strictChartGalois, strictChartMap]

/-- The map of generic fibres over `K^nr` commutes with the Galois automorphisms. -/
theorem strictChartGenericGalois_comp_strictChartGenericMap :
    strictChartGenericGalois f₁ σ hσ ≫ strictChartGenericMap ι u hu =
      strictChartGenericMap ι u hu ≫ strictChartGenericGalois f₂ σ hσ := by
  apply pullback.hom_ext
  · simp only [strictChartGenericGalois, strictChartGenericMap, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc]
    rw [strictChartGalois_comp_strictChartMap]
  · simp [strictChartGenericGalois, strictChartGenericMap, pullback.map]

/-- The map of geometric generic fibres commutes with the Galois automorphisms. -/
theorem traitNearbyGenericGalois_comp_traitNearbyGenericMap :
    traitNearbyGenericGalois f₁ σ hσ ≫ traitNearbyGenericMap ι u hu =
      traitNearbyGenericMap ι u hu ≫ traitNearbyGenericGalois f₂ σ hσ := by
  apply pullback.hom_ext
  · simp only [traitNearbyGenericGalois, traitNearbyGenericMap, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc]
    rw [strictChartGenericGalois_comp_strictChartGenericMap]
  · simp [traitNearbyGenericGalois, traitNearbyGenericMap, pullback.map]

end GaloisSquares

section TriangleMap

/-- Third components of the images of a composite under a functor to triangles. -/
theorem triangle_map_comp_hom₃ {C D : Type*} [Category C] [Category D] [HasShift D ℤ]
    (T : C ⥤ Pretriangulated.Triangle D) {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (T.map a).hom₃ ≫ (T.map b).hom₃ = (T.map (a ≫ b)).hom₃ := by
  rw [T.map_comp]
  rfl

/-- The diagram chase behind `chartMapExchange_hom₃_galois`, in an arbitrary category: two
factorizations `hB`, `hA` of a common map `El`, two naturality squares and an identification of
the tails give the equivariance of `F₁Eu` with respect to the two actions. -/
theorem action_chase {C : Type*} [Category C]
    {O₀ O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₈ O₉ O₁₀ O₁₁ O₁₂ : C}
    (cs : O₀ ≅ O₁) (esA : O₀ ≅ O₈) (El : O₀ ⟶ O₇) (a : O₇ ⟶ O₆) (d : O₇ ⟶ O₁₂)
    (F₁Eu : O₁ ⟶ O₂) (F₁cu : O₂ ⟶ O₃) (E₁ : O₃ ⟶ O₄) (c₁ : O₄ ⟶ O₅) (E₁' : O₂ ⟶ O₆)
    (b : O₆ ⟶ O₄) (q : O₁ ⟶ O₈) (FmE₂ : O₈ ⟶ O₉) (Fmc₂ : O₉ ⟶ O₁₀) (fm : O₈ ⟶ O₁₀)
    (Eu : O₁₀ ⟶ O₁₁) (Eu' : O₉ ⟶ O₁₂) (e : O₁₂ ⟶ O₁₁) (cu : O₁₁ ⟶ O₅)
    (hB : El ≫ a = cs.hom ≫ F₁Eu ≫ E₁') (hA : El ≫ d = esA.hom ≫ FmE₂ ≫ Eu')
    (nat₁ : F₁cu ≫ E₁ = E₁' ≫ b) (nat₂ : Fmc₂ ≫ Eu = Eu' ≫ e)
    (htail : a ≫ b ≫ c₁ = d ≫ e ≫ cu) (hq : q ≫ esA.inv = cs.inv)
    (hfm : fm = FmE₂ ≫ Fmc₂) :
    F₁Eu ≫ F₁cu ≫ E₁ ≫ c₁ = q ≫ fm ≫ Eu ≫ cu := by
  have hq' : cs.hom ≫ q = esA.hom := by
    rw [Iso.comp_inv_eq] at hq
    rw [hq, Iso.hom_inv_id_assoc]
  rw [← cancel_epi cs.hom]
  calc cs.hom ≫ F₁Eu ≫ F₁cu ≫ E₁ ≫ c₁ = (cs.hom ≫ F₁Eu ≫ E₁') ≫ b ≫ c₁ := by
        rw [reassoc_of% nat₁]; simp only [Category.assoc]
    _ = El ≫ d ≫ e ≫ cu := by rw [← hB, Category.assoc, htail]
    _ = esA.hom ≫ FmE₂ ≫ (Fmc₂ ≫ Eu) ≫ cu := by
        rw [← Category.assoc, hA, nat₂]; simp only [Category.assoc]
    _ = cs.hom ≫ q ≫ fm ≫ Eu ≫ cu := by
        rw [← reassoc_of% hq', hfm]; simp only [Category.assoc]

end TriangleMap

end Langlands.Henniart.Laumon
