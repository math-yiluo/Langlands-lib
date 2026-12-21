import Langlands.Representation.Aubert.General.BlockFunctor

/-! # Gluing natural isomorphisms on finitely many components -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
universe uG uI uV uC vC

namespace Langlands.SmoothRep

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {I : Type uI} [Fintype I] [DecidableEq I]
  {P : I → ObjectProperty (SmoothRep.{0,uG,uV} ℂ G)} (hP : Renard.IsCategoryDecomposition P)
  {X Y : SmoothRep.{0,uG,uV} ℂ G}

theorem sum_blockProj_in (X : SmoothRep.{0,uG,uV} ℂ G) :
    ∑ i, blockProj hP i X ≫ blockIn hP i X = 𝟙 X := by
  apply Limits.Cofan.IsColimit.hom_ext (hP.1 X).choose_spec.choose_spec.2.some
  intro i
  change blockIn hP i X ≫ _ = blockIn hP i X ≫ _
  rw [Preadditive.comp_sum, Finset.sum_eq_single i, blockIn_proj_assoc, Category.comp_id]
  · intro j _ hji
    rw [← Category.assoc, show blockIn hP i X ≫ blockProj hP j X = 0 from
      inj_cofanProjection_ne (hP.1 X).choose_spec.choose_spec.2.some hji.symm, Limits.zero_comp]
  · simp

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (F D : SmoothRep.{0,uG,uV} ℂ G ⥤ C) [F.Additive] [D.Additive]

/-- Additive functors send the inclusions to a jointly epimorphic family. -/
theorem map_blockIn_ext {Z : C} {f g : F.obj X ⟶ Z}
    (h : ∀ i, F.map (blockIn hP i X) ≫ f = F.map (blockIn hP i X) ≫ g) : f = g := by
  have he : ∑ i, F.map (blockProj hP i X) ≫ F.map (blockIn hP i X) = 𝟙 (F.obj X) := by
    simpa only [Functor.map_sum, Functor.map_comp, F.map_id] using
      congrArg F.map (sum_blockProj_in hP X)
  rw [← Category.id_comp f, ← Category.id_comp g, ← he, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl (fun i _ => by rw [Category.assoc, h i, Category.assoc])

/-- Sum the component comparisons through the inclusions and projections. -/
def fromBlockMaps (a : ∀ i, F.obj (blockObject hP i X) ⟶ D.obj (blockObject hP i X)) :
    F.obj X ⟶ D.obj X :=
  ∑ i, F.map (blockProj hP i X) ≫ a i ≫ D.map (blockIn hP i X)

omit [D.Additive] in
@[reassoc] theorem in_fromBlockMaps
    (a : ∀ i, F.obj (blockObject hP i X) ⟶ D.obj (blockObject hP i X)) (i : I) :
    F.map (blockIn hP i X) ≫ fromBlockMaps hP F D a = a i ≫ D.map (blockIn hP i X) := by
  unfold fromBlockMaps
  rw [Preadditive.comp_sum, Finset.sum_eq_single i, ← Category.assoc, ← Functor.map_comp,
    blockIn_proj, F.map_id, Category.id_comp]
  · intro j _ hji
    rw [← Category.assoc, ← Functor.map_comp, show blockIn hP i X ≫ blockProj hP j X = 0 from
      inj_cofanProjection_ne (hP.1 X).choose_spec.choose_spec.2.some hji.symm,
      Functor.map_zero, Limits.zero_comp]
  · simp

/-- An isomorphism on the images of all components gives one on the whole object. -/
def fromBlockIsos (a : ∀ i, F.obj (blockObject hP i X) ≅ D.obj (blockObject hP i X)) :
    F.obj X ≅ D.obj X where
  hom := fromBlockMaps hP F D (fun i => (a i).hom)
  inv := fromBlockMaps hP D F (fun i => (a i).inv)
  hom_inv_id := by
    apply map_blockIn_ext hP F
    intro i
    rw [in_fromBlockMaps_assoc, in_fromBlockMaps, Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    apply map_blockIn_ext hP D
    intro i
    rw [in_fromBlockMaps_assoc, in_fromBlockMaps, Iso.inv_hom_id_assoc, Category.comp_id]

/-- Compare the functors on a full subcategory by comparing the images of
all the components of objects of that subcategory. -/
def glueBlockIsos (Q : ObjectProperty (SmoothRep.{0,uG,uV} ℂ G))
    (a : ∀ (X : Q.FullSubcategory) i,
      F.obj (blockObject hP i X.obj) ≅ D.obj (blockObject hP i X.obj))
    (ha : ∀ {X Y : Q.FullSubcategory} (f : X ⟶ Y) (i : I),
      F.map ((blockFunctor hP i).map f.hom) ≫ (a Y i).hom =
        (a X i).hom ≫ D.map ((blockFunctor hP i).map f.hom)) :
    Q.ι ⋙ F ≅ Q.ι ⋙ D :=
  NatIso.ofComponents (fun X => fromBlockIsos hP F D (a X)) (by
    intro X Y f
    change F.map f.hom ≫ fromBlockMaps hP F D (fun i => (a Y i).hom) =
      fromBlockMaps hP F D (fun i => (a X i).hom) ≫ D.map f.hom
    apply map_blockIn_ext hP F
    intro i
    erw [← Category.assoc, ← F.map_comp, ← blockIn_natural, F.map_comp,
      Category.assoc, in_fromBlockMaps, ← Category.assoc, ha, Category.assoc,
      ← D.map_comp, blockIn_natural, D.map_comp, in_fromBlockMaps_assoc])

end Langlands.SmoothRep
