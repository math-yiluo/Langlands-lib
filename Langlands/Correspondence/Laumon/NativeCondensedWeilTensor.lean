import Langlands.MathlibBase
import WeilConjectures.WeilSheaf.Native.Projection.AdicSheafTensorSquare
import WeilConjectures.CategoryTheory.Monoidal.Mod.IsoAlgebraTensor
import WeilConjectures.CategoryTheory.Endofunctor.StrictPairTensor

/-! # Compatibility of Weil tensor with the condensed coefficient equivalence -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Endofunctor
open scoped CategoryTheory.Obj

attribute [local instance 4000] GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall
attribute [local instance 5000] AlgebraicGeometry.ProEtale.sheafMonoidalCategory
  AlgebraicGeometry.ProEtale.sheafBraidedCategory
attribute [local instance] Sheaf.symmetricCategory

namespace AlgebraicGeometry.ProEtale.CondensedRing

/-- Direct image on relative tensor projections is induced by its lax tensor map
on the underlying sheaves. -/
def ModuleLowerStarTensorProjection
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X Y : Scheme.{u}} (g : X ⟶ Y) [(lowerStar Λ g).LaxMonoidal] : Prop :=
  ∀ M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X),
    Mod.tensorObjπ ((lowerStar Λ g).obj M) ((lowerStar Λ g).obj N) ≫
        (μ (lowerStar Λ g) M N).hom =
      μ (ProEtale.lowerStar Ab.{u + 1} g) M.X N.X ≫
        (ProEtale.lowerStar Ab.{u + 1} g).map (Mod.tensorObjπ M N)

end AlgebraicGeometry.ProEtale.CondensedRing

namespace AlgebraicGeometry.ProEtale

variable (l : ℕ) [Fact l.Prime] {Z : Scheme.{u}}

local notation "E" => Equivalence.functor (adicSheafEquivCondensedMod l Z)
local notation "Λ" => Profinite.padicAlgClRingObj l

private theorem adicLowerStarTensorLeftIso_on_projection (g : Z ⟶ Z) [IsIso g]
    (M N : AdicSheaf l Z) :
    μ (lowerStar (WeilCoefficients.{u} l) g) M.X N.X ≫
        (lowerStar (WeilCoefficients.{u} l) g).map (Mod.tensorπ M N) ≫
          ((adicLowerStarTensorLeftIso l g N).hom.app M).hom =
      Mod.tensorπ ((adicLowerStar l g).obj M) ((adicLowerStar l g).obj N) := by
  let F := lowerStar (WeilCoefficients.{u} l) g
  let ρ := adicConstantSheafToLowerStar l g
  have : (Mod.mapModComap (G := F) ρ).IsEquivalence := isEquivalence_adicLowerStar l g
  exact Mod.μ_map_tensorπ_comp_tensorLeftCompMapModComapIso_hom ρ
    (fun _ _ ↦ Functor.LaxBraided.braided _ _) M N

private theorem condensedRelativeTensorIso_inv_natural
    {M M' N N' : AdicSheaf l Z} (a : M ⟶ M') (b : N ⟶ N') :
    ((E).map a ⊗ₘ (E).map b) ≫ (condensedRelativeTensorIso l Z M' N').inv =
      (condensedRelativeTensorIso l Z M N).inv ≫
        (E).map ((Mod.tensorLeftMap b).app M ≫ (Mod.tensorLeft N').map a) := by
  let U := weilCoefficientsForgetAb l Z
  apply Mod.Hom.ext
  apply (cancel_epi (Mod.tensorObjπ ((E).obj M) ((E).obj N))).mp
  simp only [Mod.comp_hom']
  rw [Mod.tensorObjπ_tensorHom_hom_assoc,
    tensorObjπ_condensedRelativeTensorIso_inv_hom,
    tensorObjπ_condensedRelativeTensorIso_inv_hom_assoc]
  change (U.map a.hom ⊗ₘ U.map b.hom) ≫ μ U M'.X N'.X ≫ U.map (Mod.tensorπ M' N') =
    μ U M.X N.X ≫ U.map (Mod.tensorπ M N) ≫
      U.map (((Mod.tensorLeftMap b).app M ≫ (Mod.tensorLeft N').map a).hom)
  rw [μ_natural_assoc, ← U.map_comp, ← U.map_comp, Mod.comp_hom',
    Mod.tensorπ_tensorLeftMap_assoc, Mod.tensorπ_map]
  rw [← Category.assoc, ← tensorHom_def']

set_option maxHeartbeats 500000 in
private theorem condensedRelativeTensorIso_inv_lowerStar (g : Z ⟶ Z) [IsIso g]
    [(CondensedRing.lowerStar Λ g).LaxMonoidal]
    (hμ : CondensedRing.ModuleLowerStarTensorProjection Λ g)
    (M N : AdicSheaf l Z) :
    let Q := CondensedRing.lowerStar Λ g
    let F := adicLowerStar l g
    let c := (adicLowerStarCompCondensedModIso l g).symm
    μ Q ((E).obj M) ((E).obj N) ≫ Q.map (condensedRelativeTensorIso l Z M N).inv ≫
        c.hom.app ((Mod.tensorLeft N).obj M) ≫
          (E).map ((adicLowerStarTensorLeftIso l g N).hom.app M) =
      (c.hom.app M ⊗ₘ c.hom.app N) ≫
        (condensedRelativeTensorIso l Z (F.obj M) (F.obj N)).inv := by
  let Q := CondensedRing.lowerStar Λ g
  let F := adicLowerStar l g
  let U := weilCoefficientsForgetAb l Z
  let G := lowerStar Ab.{u + 1} g
  let H := lowerStar (WeilCoefficients.{u} l) g
  let c := (adicLowerStarCompCondensedModIso l g).symm
  let t := (adicLowerStarTensorLeftIso l g N).hom.app M
  let α := (condensedRelativeTensorIso l Z M N).inv
  let β := (condensedRelativeTensorIso l Z (F.obj M) (F.obj N)).inv
  change μ Q ((E).obj M) ((E).obj N) ≫ Q.map α ≫
    c.hom.app ((Mod.tensorLeft N).obj M) ≫ (E).map t = (c.hom.app M ⊗ₘ c.hom.app N) ≫ β
  apply Mod.Hom.ext
  apply (cancel_epi (Mod.tensorObjπ (Q.obj ((E).obj M)) (Q.obj ((E).obj N)))).mp
  simp only [Mod.comp_hom']
  rw [Mod.tensorObjπ_tensorHom_hom_assoc]
  change Mod.tensorObjπ _ _ ≫ (μ Q ((E).obj M) ((E).obj N)).hom ≫
      G.map α.hom ≫ 𝟙 _ ≫ U.map t.hom =
    (𝟙 _ ⊗ₘ 𝟙 _) ≫ Mod.tensorObjπ ((E).obj (F.obj M)) ((E).obj (F.obj N)) ≫ β.hom
  simp only [id_tensorHom_id, Category.id_comp]
  rw [reassoc_of% (hμ ((E).obj M) ((E).obj N))]
  erw [Category.assoc, Category.id_comp, ← G.map_comp_assoc]
  change μ G (U.obj M.X) (U.obj N.X) ≫
    G.map (Mod.tensorObjπ ((E).obj M) ((E).obj N) ≫
      (condensedRelativeTensorIso l Z M N).inv.hom) ≫ U.map t.hom =
    Mod.tensorObjπ ((E).obj (F.obj M)) ((E).obj (F.obj N)) ≫
      (condensedRelativeTensorIso l Z (F.obj M) (F.obj N)).inv.hom
  erw [tensorObjπ_condensedRelativeTensorIso_inv_hom l Z M N,
    tensorObjπ_condensedRelativeTensorIso_inv_hom l Z (F.obj M) (F.obj N)]
  change μ G (U.obj M.X) (U.obj N.X) ≫
    G.map (μ U M.X N.X ≫ U.map (Mod.tensorπ M N)) ≫ U.map t.hom =
    μ U (H.obj M.X) (H.obj N.X) ≫ U.map (Mod.tensorπ (F.obj M) (F.obj N))
  calc
    _ = (μ G (U.obj M.X) (U.obj N.X) ≫ G.map (μ U M.X N.X)) ≫
          G.map (U.map (Mod.tensorπ M N)) ≫ U.map t.hom := by
      erw [G.map_comp, Category.assoc, Category.assoc]
    _ = _ := ?_
  erw [← lowerStarForgetAb_tensor l g M.X N.X]
  change μ U (H.obj M.X) (H.obj N.X) ≫
    U.map (μ H M.X N.X) ≫ U.map (H.map (Mod.tensorπ M N)) ≫ U.map t.hom =
    μ U (H.obj M.X) (H.obj N.X) ≫ U.map (Mod.tensorπ (F.obj M) (F.obj N))
  erw [← U.map_comp_assoc, ← U.map_comp, adicLowerStarTensorLeftIso_on_projection l g M N]

end AlgebraicGeometry.ProEtale

private theorem tensorStrComparison {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory D] {F : C ⥤ C} {Q : D ⥤ D} [Q.Monoidal] {E : C ⥤ D}
    (c : E ⋙ Q ≅ F ⋙ E) {A B P P' : C}
    (a : F.obj A ⟶ A) (b : F.obj B ⟶ B)
    (α : E.obj A ⊗ E.obj B ⟶ E.obj P) (β : E.obj (F.obj A) ⊗ E.obj (F.obj B) ⟶ E.obj P')
    (t : F.obj P ⟶ P') (s : P' ⟶ P)
    (ht : μ Q (E.obj A) (E.obj B) ≫ Q.map α ≫ c.hom.app P ≫ E.map t =
      (c.hom.app A ⊗ₘ c.hom.app B) ≫ β)
    (hs : (E.map a ⊗ₘ E.map b) ≫ α = β ≫ E.map s) :
    Q.map α ≫ c.hom.app P ≫ E.map (t ≫ s) =
      Functor.OplaxMonoidal.δ Q (E.obj A) (E.obj B) ≫
        ((c.hom.app A ≫ E.map a) ⊗ₘ (c.hom.app B ≫ E.map b)) ≫ α := by
  apply (cancel_epi (μ Q (E.obj A) (E.obj B))).mp
  simp only [Functor.Monoidal.μ_δ_assoc, E.map_comp, ← tensorHom_comp_tensorHom_assoc]
  rw [reassoc_of% ht, ← hs]

private def tensorTransportIso {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory D] {F : C ⥤ C} {Q : D ⥤ D} [Q.Monoidal] {E : C ⥤ D}
    (c : E ⋙ Q ≅ F ⋙ E) (M N P : IsoAlgebra F)
    (α : E.obj M.carrier ⊗ E.obj N.carrier ≅ E.obj P.carrier)
    (h : Q.map α.hom ≫ c.hom.app P.carrier ≫ E.map P.str.hom =
      Functor.OplaxMonoidal.δ Q (E.obj M.carrier) (E.obj N.carrier) ≫
        ((c.hom.app M.carrier ≫ E.map M.str.hom) ⊗ₘ
          (c.hom.app N.carrier ≫ E.map N.str.hom)) ≫ α.hom) :
    (IsoAlgebra.tensorWith Q ((IsoAlgebra.mapOfNatIso c).obj N).str).obj
        ((IsoAlgebra.mapOfNatIso c).obj M) ≅
      (IsoAlgebra.mapOfNatIso c).obj P := by
  refine IsoAlgebra.isoMk α ?_
  change Q.map α.hom ≫ (c.hom.app P.carrier ≫ E.map P.str.hom) =
    (Functor.OplaxMonoidal.δ Q (E.obj M.carrier) (E.obj N.carrier) ≫
      ((c.hom.app M.carrier ≫ E.map M.str.hom) ⊗ₘ
        (c.hom.app N.carrier ≫ E.map N.str.hom))) ≫ α.hom
  simpa only [Category.assoc] using h

namespace AlgebraicGeometry.ProEtale

variable (l : ℕ) [Fact l.Prime] {Z : Scheme.{u}}

local notation "Λ" => Profinite.padicAlgClRingObj l

private abbrev adicPairTensor (g : Z ≅ Z) (L : IsoAlgebra (adicLowerStar l g.hom)) :
    IsoAlgebra (adicLowerStar l g.hom) ⥤ IsoAlgebra (adicLowerStar l g.hom) := by
  let F := lowerStar (WeilCoefficients.{u} l) g.hom
  let ρ := adicConstantSheafToLowerStar l g.hom
  haveI : (Mod.mapModComap (G := F) ρ).IsEquivalence :=
    isEquivalence_adicLowerStar l g.hom
  exact Mod.isoAlgebraTensor ρ (fun _ _ ↦ Functor.LaxBraided.braided _ _) L

private abbrev pairToCondensed (g : Z ≅ Z) :
    IsoAlgebra (adicLowerStar l g.hom) ⥤ IsoAlgebra (CondensedRing.lowerStar Λ g.hom) :=
  IsoAlgebra.mapOfNatIso (adicLowerStarCompCondensedModIso l g.hom).symm

private abbrev condensedPairTensor (g : Z ≅ Z) [(CondensedRing.lowerStar Λ g.hom).Monoidal]
    (L : IsoAlgebra (adicLowerStar l g.hom)) :
    IsoAlgebra (CondensedRing.lowerStar Λ g.hom) ⥤ IsoAlgebra (CondensedRing.lowerStar Λ g.hom) :=
  IsoAlgebra.tensorWith (CondensedRing.lowerStar Λ g.hom) ((pairToCondensed l g).obj L).str

private def condensedTensorComponent (g : Z ≅ Z) [m : (CondensedRing.lowerStar Λ g.hom).Monoidal]
    (hμ : @CondensedRing.ModuleLowerStarTensorProjection Λ _ _ Z Z g.hom m.toLaxMonoidal)
    (L M : IsoAlgebra (adicLowerStar l g.hom)) :
    (condensedPairTensor l g L).obj ((pairToCondensed l g).obj M) ≅
      (pairToCondensed l g).obj ((adicPairTensor l g L).obj M) := by
  let F := adicLowerStar l g.hom
  let c := (adicLowerStarCompCondensedModIso l g.hom).symm
  let A := M.carrier
  let B := L.carrier
  let t := (adicLowerStarTensorLeftIso l g.hom B).hom.app A
  let α := (condensedRelativeTensorIso l Z A B).symm
  let β := (condensedRelativeTensorIso l Z (F.obj A) (F.obj B)).inv
  let sA := M.str.hom
  let sB := L.str.hom
  let s := (Mod.tensorLeftMap sB).app (F.obj A) ≫ (Mod.tensorLeft B).map sA
  exact tensorTransportIso c M L ((adicPairTensor l g L).obj M) α
    (tensorStrComparison c sA sB α.hom β t s
      (@condensedRelativeTensorIso_inv_lowerStar l _ Z g.hom _ m.toLaxMonoidal hμ A B)
      (condensedRelativeTensorIso_inv_natural l sA sB))

private theorem condensedTensorComponent_naturality (g : Z ≅ Z)
    [m : (CondensedRing.lowerStar Λ g.hom).Monoidal]
    (hμ : @CondensedRing.ModuleLowerStarTensorProjection Λ _ _ Z Z g.hom m.toLaxMonoidal)
    (L : IsoAlgebra (adicLowerStar l g.hom))
    {M N : IsoAlgebra (adicLowerStar l g.hom)} (a : M ⟶ N) :
    (pairToCondensed l g ⋙ condensedPairTensor l g L).map a ≫
        (condensedTensorComponent l g hμ L N).hom =
      (condensedTensorComponent l g hμ L M).hom ≫
        (adicPairTensor l g L ⋙ pairToCondensed l g).map a := by
  let E := (adicSheafEquivCondensedMod l Z).functor
  apply IsoAlgebra.hom_ext
  change (E.map a.hom.f ⊗ₘ 𝟙 _) ≫ (condensedRelativeTensorIso l Z N.carrier L.carrier).inv =
    (condensedRelativeTensorIso l Z M.carrier L.carrier).inv ≫
      E.map ((Mod.tensorLeft L.carrier).map a.hom.f)
  have h := condensedRelativeTensorIso_inv_natural l a.hom.f (𝟙 L.carrier)
  rw [← E.map_id L.carrier]
  simpa only [Mod.tensorLeftMap_id, NatTrans.id_app, Category.id_comp] using h

private def adicPairTensorCompCondensedIso (g : Z ≅ Z) [m : (CondensedRing.lowerStar Λ g.hom).Monoidal]
    (hμ : @CondensedRing.ModuleLowerStarTensorProjection Λ _ _ Z Z g.hom m.toLaxMonoidal)
    (L : IsoAlgebra (adicLowerStar l g.hom)) :
    adicPairTensor l g L ⋙ pairToCondensed l g ≅
      pairToCondensed l g ⋙ condensedPairTensor l g L :=
  (NatIso.ofComponents (condensedTensorComponent l g hμ L)
    (fun _ ↦ condensedTensorComponent_naturality l g hμ L _)).symm

end AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.ProEtaleWeilSheaf

open ProEtale

variable (k : Type u) [Field k] [Finite k] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]
  (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))]

local notation "Λ" => Profinite.padicAlgClRingObj l

/-- The condensed coefficient equivalence carries the native fixed-factor Weil tensor
to tensoring Frobenius pairs when the tensorator of direct image along inverse
Frobenius has the prescribed action on relative tensor projections. -/
def tensorFunctorCompToCondensedIsoOfTensorator (L : ProEtaleWeilSheaf k l X)
    (s : (CondensedRing.lowerStar Λ
      (X ↘ Spec (CommRingCat.of k)).geometricGaloisFrobenius.asIso.inv).Monoidal)
    (hμ : @CondensedRing.ModuleLowerStarTensorProjection Λ _ _ _ _
      (X ↘ Spec (CommRingCat.of k)).geometricGaloisFrobenius.asIso.inv s.toLaxMonoidal) :
    letI := s
    tensorFunctor k l X L ⋙ toCondensed k l X ≅
      toCondensed k l X ⋙ IsoAlgebra.tensorWith
        (CondensedRing.lowerStar Λ (X ↘ Spec (CommRingCat.of k)).geometricGaloisFrobenius.asIso.inv)
        ((toCondensed k l X).obj L).str := by
  let g := (X ↘ Spec (CommRingCat.of k)).geometricGaloisFrobenius.asIso.symm
  letI : (CondensedRing.lowerStar Λ g.hom).Monoidal := s
  exact ProEtale.adicPairTensorCompCondensedIso l g hμ L

end AlgebraicGeometry.ProEtaleWeilSheaf
