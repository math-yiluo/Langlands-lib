import Langlands.Ngo.Support.CharacterStalk
import Langlands.Ngo.Support.LocalCapLift
import Langlands.Ngo.Support.SupportOrthogonality

/-! # Equivariant local cap maps and the stable character summand -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

universe u v
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

private lemma natural_cap {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F G : C ⥤ E} {U : C ⥤ D} {T : D ⥤ D} {H I : D ⥤ E}
    (α : F ≅ U ⋙ H) (β : G ≅ U ⋙ I) (δ : T ⋙ H ≅ I)
    {A : C} (f : U.obj A ⟶ T.obj (U.obj A)) (a : A ⟶ A)
    (ha : U.map a ≫ f = f ≫ T.map (U.map a)) :
    F.map a ≫ α.hom.app A ≫ H.map f ≫ δ.hom.app (U.obj A) ≫ β.inv.app A =
      (α.hom.app A ≫ H.map f ≫ δ.hom.app (U.obj A) ≫ β.inv.app A) ≫ G.map a := by
  rw [α.hom.naturality_assoc, CategoryTheory.Functor.comp_map, ← H.map_comp_assoc,
    ha, H.map_comp, Category.assoc]
  have hδ := δ.hom.naturality (U.map a)
  simp only [CategoryTheory.Functor.comp_map] at hδ
  rw [reassoc_of% hδ, ← CategoryTheory.Functor.comp_map U I, β.inv.naturality]
  simp only [Category.assoc]

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {x : X} {y : Y} {Γ : Type v}
    {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]

/-- Commutation after pullback implies the degree-by-degree equality on
stalks, using the comparison on both sides of the shift. -/
theorem localCapMap_equivariant [TopologicalSpace.NoetherianSpace Y] (g : Y ⟶ X)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
    {A : Db ℓ X} (f : (pull ℓ g).obj A ⟶ ((pull ℓ g).obj A) ⟦(-1 : ℤ)⟧) (a : A ⟶ A)
    (ha : (pull ℓ g).map a ≫ f = f ≫ (shiftFunctor (Db ℓ Y) (-1 : ℤ)).map ((pull ℓ g).map a))
    (m : ℤ) : (stalk ℓ X x m).map a ≫ localCapMap ℓ g θ A f m =
      localCapMap ℓ g θ A f m ≫ (stalk ℓ X x (m - 1)).map a :=
  natural_cap (compareStalk ℓ g θ m) (compareStalk ℓ g θ (m - 1)) (capStalkShift ℓ y m) f a ha

/-- The lifts of the component operators commute with a local degree
minus one representative of each generator on the ambient complex. -/
def HasEquivariantCaps (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} {Γ : Type v} {A : Db ℓ X}
    (φ : Γ → End A) (x : X) (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)] : Prop :=
  ∀ v : V, ∃ (Y : Scheme.{u}) (_ : TopologicalSpace.NoetherianSpace Y)
    (g : Y ⟶ X) (y : Y) (_ : g y = x)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
    (f : (pull ℓ g).obj A ⟶ ((pull ℓ g).obj A) ⟦(-1 : ℤ)⟧),
    (IsOpenImmersion g ∨ ∃ hg : PreservesHeart ℓ g, PreservesSimpleBoundary ℓ g hg) ∧
    (∀ (m : ℤ) (z : stalkSpace ℓ A x m),
      ExteriorAlgebra.ι (PadicAlgCl ℓ) v • DirectSum.of (stalkSpace ℓ A x) m z =
        DirectSum.of (stalkSpace ℓ A x) (m - 1) (localCapMap ℓ g θ A f m z)) ∧
    ∀ t, (pull ℓ g).map (φ t).asHom ≫ f =
      f ≫ (shiftFunctor (Db ℓ Y) (-1 : ℤ)).map ((pull ℓ g).map (φ t).asHom)

/-- Direct sum over all ordinary degrees of the local calculation. -/
theorem HasEquivariantCaps.commutes {A : Db ℓ X} {φ : Γ → End A}
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    (caps : HasEquivariantCaps ℓ φ x V) (t : Γ) :
    CommutesWithGenerators V (stalkTotalMap ℓ x (φ t).asHom) := by
  intro v a
  obtain ⟨Y, _, g, y, _, θ, f, _, hf, ht⟩ := caps v
  induction a using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb, smul_add]
  | of i z =>
    have h := localCapMap_equivariant g θ f (φ t).asHom (ht t) i
    change stalkTotalMap ℓ x (φ t).asHom
      (_ • DirectSum.of (stalkSpace ℓ A x) i z) =
        _ • stalkTotalMap ℓ x (φ t).asHom (DirectSum.of (stalkSpace ℓ A x) i z)
    rw [hf, stalkTotalMap, DirectSum.lmap_of, DirectSum.lmap_of, hf]
    exact congrArg (DirectSum.of (stalkSpace ℓ A x) (i - 1))
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h.symm) z)

/-- Apply the free character criterion to the trivial character. There is
no separate commutation test for coefficient scalars in this case. -/
theorem HasEquivariantCaps.stable {K : Type u} [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] {S : Over (Spec (.of K))} [LocallyOfFiniteType S.hom]
    [QuasiCompact S.hom] [IsSeparated S.hom] [CommGroup Γ]
    {A C : Db ℓ S.left} {φ : Γ → End A} {c : Retract C A} {b : S.left}
    [Module.Finite (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A b)]
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A b)]
    [Module.Finite (PadicAlgCl ℓ) (stalkTotal ℓ A b)]
    [Module.Free (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A b)]
    (caps : HasEquivariantCaps ℓ φ b V) (free : FreeCharacterStalks ℓ S 1 φ c) :
    FreeInducedAction V (stalkTotalMap ℓ b c.i) (stalkTotalMap ℓ b c.r) :=
  free b V caps.commutes (.inl rfl)

end Langlands.Ngo.Nonstandard
