import WeilConjectures.TraceFormula.Specialization.NearbyCyclesTateTwist
import Langlands.CategoryTheory.CompositionEquality

/-!
# The inverse of the twist of nearby cycles

For a nearby-cycles model `M`, a dualizable `W` on the total space and `e : Lε^* T ≅ Lj^* W`, the
inverse of `NearbyCyclesModel.nearbyCyclesTwistIso`, `Ψ A ⊗ Li^* W ⟶ Ψ (A ⊗ T)`, is the tensorator
of `Li^*` followed by `Li^*` of the projection morphism of `Lj^* ⊣ Rj_*` at `(Lε^* A, W)`, of
`Rj_*` of `Lε^* A ◁ e⁻¹` and of `Rj_*` of the tensorator of `Lε^*`
(`nearbyCyclesTwistIso_inv_eq`). The computation is the abstract identity
`CategoryTheory.Adjunction.map_whiskerLeft_unit_comp_tensor_eq`.
-/

universe u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace Langlands.Henniart.Laumon

/-- For an adjunction `F ⊣ G` with `F` monoidal, lax monoidal functors `E` and `I` and an
isomorphism `e : E T ≅ F W`, `I` of the unit of `W` followed by `G e⁻¹`, the lax tensor map of `I`
and `I` of the lax tensor map of `G` (the transpose of the tensor product of the counits) and of
`G` of the tensorator of `E` is the tensorator of `I` followed by `I` of the projection morphism at
`(E A, W)`, of `G (E A ◁ e⁻¹)` and of `G` of the tensorator of `E`. -/
theorem _root_.CategoryTheory.Adjunction.map_whiskerLeft_unit_comp_tensor_eq
    {B C D S : Type*} [Category B] [Category C] [Category D] [Category S]
    [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory S]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) [F.Monoidal] (E : B ⥤ C) (I : D ⥤ S)
    [E.LaxMonoidal] [I.LaxMonoidal] (W : D) {T : B} (e : E.obj T ≅ F.obj W) (A : B) :
    I.obj (G.obj (E.obj A)) ◁ I.map (adj.unit.app W ≫ G.map e.inv) ≫
      (Functor.LaxMonoidal.μ I _ _ ≫ I.map
        (adj.homEquiv _ _ (Functor.OplaxMonoidal.δ F _ _ ≫
          (adj.counit.app (E.obj A) ⊗ₘ adj.counit.app (E.obj T))) ≫
            G.map (Functor.LaxMonoidal.μ E A T))) =
    Functor.LaxMonoidal.μ I (G.obj (E.obj A)) W ≫
      I.map (adj.projectionMorphism (E.obj A) W ≫ G.map (E.obj A ◁ e.inv) ≫
        G.map (Functor.LaxMonoidal.μ E A T)) := by
  let := adj.rightAdjointLaxMonoidal
  have hunit : G.obj (E.obj A) ◁ adj.unit.app W ≫
      Functor.LaxMonoidal.μ G (E.obj A) (F.obj W) = adj.projectionMorphism (E.obj A) W :=
    adj.whiskerLeft_unit_comp_homEquiv (E.obj A) W
  have key : G.obj (E.obj A) ◁ (adj.unit.app W ≫ G.map e.inv) ≫
      Functor.LaxMonoidal.μ G (E.obj A) (E.obj T) =
        adj.projectionMorphism (E.obj A) W ≫ G.map (E.obj A ◁ e.inv) := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.LaxMonoidal.μ_natural_right, ← Category.assoc, hunit]
  change I.obj (G.obj (E.obj A)) ◁ I.map (adj.unit.app W ≫ G.map e.inv) ≫
    (Functor.LaxMonoidal.μ I _ _ ≫ I.map
      (Functor.LaxMonoidal.μ G (E.obj A) (E.obj T) ≫
        G.map (Functor.LaxMonoidal.μ E A T))) = _
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← I.map_comp, ← Category.assoc, key,
    Category.assoc]
  rfl

/-- `G` of a morphism out of `X ⊗ Y` is unchanged by precomposing with `G` of `X` whiskered with
the inverse of the identity isomorphism of `Y`. -/
theorem _root_.CategoryTheory.Functor.map_eq_map_whiskerLeft_refl_inv_comp_map
    {C D : Type*} [Category C] [Category D] [MonoidalCategory C] (G : C ⥤ D) (X Y : C) {Z : C}
    (g : X ⊗ Y ⟶ Z) : G.map g = G.map (X ◁ (Iso.refl Y).inv) ≫ G.map g := by
  simp

/-- An equation `n = m ≫ I.map (p ≫ G.map (X ◁ (Iso.refl Y).inv) ≫ G.map g)` gives
`m ≫ I.map (p ≫ G.map g) = n`: the whiskered identity drops out. -/
theorem _root_.CategoryTheory.Functor.comp_map_comp_map_eq_of_whiskerLeft_refl
    {S D C : Type*} [Category S] [Category D] [Category C] [MonoidalCategory C]
    (I : D ⥤ S) (G : C ⥤ D) {N : S} {R : D} {X Y Z : C} {n : N ⟶ I.obj (G.obj Z)}
    {m : N ⟶ I.obj R} {p : R ⟶ G.obj (X ⊗ Y)} {g : X ⊗ Y ⟶ Z}
    (h : n = m ≫ I.map (p ≫ G.map (X ◁ (Iso.refl Y).inv) ≫ G.map g)) :
    m ≫ I.map (p ≫ G.map g) = n := by
  rw [h]
  simp

end Langlands.Henniart.Laumon

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

/-- The inverse of the twist of nearby cycles `Ψ (A ⊗ T) ≅ Ψ A ⊗ Li^* W`: the tensorator of
`Li^*`, followed by `Li^*` of the projection morphism of `Lj^* ⊣ Rj_*` at `(Lε^* A, W)`, of
`Rj_* (Lε^* A ◁ e⁻¹)` and of `Rj_*` of the tensorator of `Lε^*`. -/
theorem _root_.Langlands.Henniart.Laumon.nearbyCyclesTwistIso_inv_eq
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X X' : Scheme.{u}} (M : NearbyCyclesModel X X')
    {W : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology M.total) Ab.{u + 1})
      (condensedRingObj Λ M.total))} (hW : IsDualizable W)
    {T : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    (e : L((M.ε)^*⟦Λ⟧).obj T ≅ L((M.j)^*⟦Λ⟧).obj W)
    (A : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    (M.nearbyCyclesTwistIso Λ hW e A).inv =
      Functor.LaxMonoidal.μ L((M.i)^*⟦Λ⟧) (R((M.j)_*⟦Λ⟧).obj (L((M.ε)^*⟦Λ⟧).obj A)) W ≫
        L((M.i)^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ M.j).projectionMorphism
              (L((M.ε)^*⟦Λ⟧).obj A) W ≫
            R((M.j)_*⟦Λ⟧).map (L((M.ε)^*⟦Λ⟧).obj A ◁ e.inv) ≫
            R((M.j)_*⟦Λ⟧).map (Functor.LaxMonoidal.μ L((M.ε)^*⟦Λ⟧) A T)) :=
  (derivedUpperStarLowerStarAdjunction Λ M.j).map_whiskerLeft_unit_comp_tensor_eq
    L((M.ε)^*⟦Λ⟧) L((M.i)^*⟦Λ⟧) W e A

end AlgebraicGeometry.ProEtale.CondensedRing
