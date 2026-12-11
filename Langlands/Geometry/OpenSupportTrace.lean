import WeilConjectures.SmoothPurity.UpperShriekUnitOpenImmersionComp
import WeilConjectures.TraceFormula.LocalTerm
import WeilConjectures.TraceFormula.OpenPieceCoherence

/-! # Open restrictions of Borel–Moore sections and unit counits -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [-instance] ModuleObjectRingedComparison.coefficientMonoid
attribute [local instance 4000]
  GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
  CategoryTheory.Mod.instAbelian
attribute [local instance 5000] AlgebraicGeometry.ProEtale.sheafMonoidalCategory

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {X Y Z : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

/-- Restriction of Borel–Moore sections along open immersions is functorial. -/
theorem BorelMooreSection.restrict_comp (a : X ⟶ Y) (b : Y ⟶ Z)
    [IsOpenImmersion a.left] [IsOpenImmersion b.left] [IsOpenImmersion (a ≫ b).left]
    (γ : BorelMooreSection ℓ Z) :
    (γ.restrict b).restrict a = γ.restrict (a ≫ b) := by
  let e := boundedConstructibleUpperShriekComp_padicAlgCl ℓ a b
  have hunit :
      (boundedConstructibleUpperShriekUnitIso_padicAlgCl ℓ (a ≫ b)).inv ≫ e.hom.app (𝟙_ _) =
        (boundedConstructibleUpperShriekUnitIso_padicAlgCl ℓ a).inv ≫
          (boundedConstructibleUpperShriek ℓ a).map
            (boundedConstructibleUpperShriekUnitIso_padicAlgCl ℓ b).inv := by
    rw [← cancel_mono ((boundedConstructibleUpperShriek ℓ a).map
      (boundedConstructibleUpperShriekUnitIso_padicAlgCl ℓ b).hom ≫
        (boundedConstructibleUpperShriekUnitIso_padicAlgCl ℓ a).hom)]
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id]
    change (boundedConstructibleUpperShriekUnitIso_padicAlgCl ℓ (a ≫ b)).inv ≫
        ((boundedConstructibleUpperShriekComp_padicAlgCl ℓ a b).hom.app _ ≫ _) = _
    rw [boundedConstructibleUpperShriekUnitIso_padicAlgCl_comp, Iso.inv_hom_id,
      (boundedConstructibleUpperShriek ℓ a).map_id, Category.id_comp, Iso.inv_hom_id]
  have hdual : e.hom.app (dualizingComplex' ℓ Z) ≫
      (boundedConstructibleUpperShriek ℓ a).map (dualizingComplexComp ℓ b).hom ≫
        (dualizingComplexComp ℓ a).hom =
        (dualizingComplexComp ℓ (a ≫ b)).hom := by
    rw [← cancel_epi (dualizingComplexComp ℓ (a ≫ b)).inv, ← Category.assoc, ←
      dualizingComplexComp_inv_comp]
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id]
    rw [(boundedConstructibleUpperShriek ℓ a).map_id, Category.id_comp, Iso.inv_hom_id]
  have hn := e.hom.naturality γ
  simp only [Functor.comp_map] at hn
  simp only [restrict, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hunit, ← reassoc_of% hn, hdual]

private irreducible_def openAdjunction (j : X ⟶ Y) [IsOpenImmersion j.left] :
    boundedConstructibleLowerShriek ℓ j ⊣
      boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ j :=
  (boundedConstructibleUpperShriekAdjunction ℓ j).ofNatIsoRight
    (boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j)

variable (ℓ) in
/-- Extension by zero of the unit maps to the ambient unit by the open immersion counit. -/
irreducible_def openUnitCounit (j : X ⟶ Y) [IsOpenImmersion j.left] :
    (boundedConstructibleLowerShriek ℓ j).obj (𝟙_ _) ⟶ 𝟙_ _ :=
  (boundedConstructibleLowerShriek ℓ j).map
      (Functor.Monoidal.εIso
        (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ j)).hom ≫
    (openAdjunction j).counit.app (𝟙_ _)

theorem openUnitCounit_eq_exceptionalCounit (j : X ⟶ Y) [IsOpenImmersion j.left] :
    openUnitCounit ℓ j =
      (boundedConstructibleLowerShriek ℓ j).map
        (boundedConstructibleUpperShriekUnitIso_padicAlgCl ℓ j).inv ≫
      (boundedConstructibleUpperShriekAdjunction ℓ j).counit.app _ := by
  simp only [openUnitCounit_def, openAdjunction_def,
    boundedConstructibleUpperShriekUnitIso_padicAlgCl, Iso.trans_inv,
    Iso.symm_inv, Iso.app_inv, Functor.map_comp, Category.assoc, Adjunction.ofNatIsoRight_counit,
    NatTrans.comp_app, Functor.whiskerRight_app]

section OpenBaseChange

variable {T : Over (Spec (.of k))} [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    [IsSeparated T.hom] {a : T ⟶ X} {b : T ⟶ Z} {j : X ⟶ Y} {i : Z ⟶ Y}
    [IsOpenImmersion j.left] [IsOpenImmersion b.left]

/-- Compact-support base change commutes with the counits of open immersions. -/
private theorem openCounit_baseChange (sq : IsPullback a b j i)
    (M : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    (boundedConstructibleUpperStar _ ℓ i).map ((openAdjunction j).counit.app M) =
      (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).app
          ((boundedConstructibleUpperStar _ ℓ j).obj M) ≫
        (boundedConstructibleLowerShriek ℓ b).map
          ((boundedConstructiblePullbackSquareComparison _ ℓ sq.toCommSq.flip).hom.app M) ≫
        (openAdjunction b).counit.app ((boundedConstructibleUpperStar _ ℓ i).obj M) := by
  have hbase := boundedConstructibleLowerShriekBaseChange_padicAlgCl_of_isOpenImmersion ℓ sq
    ((boundedConstructibleUpperStar _ ℓ j).obj M)
  have h := Adjunction.exchangeLeft_app_comp_map_counit_app
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ j)
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ b)
    (boundedConstructiblePullbackSquareComparison _ ℓ sq.toCommSq.flip) M
  rw [← boundedConstructibleOpenImmersionLowerShriekBaseChange'_eq_exchangeLeft _ ℓ
    sq.toCommSq] at h
  rw [openAdjunction_def, openAdjunction_def, counit_app_ofNatIsoRight_upperShriekIsoUpperStar,
    counit_app_ofNatIsoRight_upperShriekIsoUpperStar, Functor.map_comp, ← hbase]
  simp only [Category.assoc]
  rw [h,
    reassoc_of% (boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl ℓ b).hom.naturality
      ((boundedConstructiblePullbackSquareComparison _ ℓ sq.toCommSq.flip).hom.app M)]

omit [IsOpenImmersion j.left] [IsOpenImmersion b.left] in
private theorem upperStarUnit_eqToHom {f f' : T ⟶ Y} (h : f = f') :
    eqToHom (congrArg (fun g : T ⟶ Y ↦
        (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj (𝟙_ _)) h) ≫
      (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ f')).inv =
        (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ f)).inv := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

private theorem map_openCounit_comp (sq : IsPullback a b j i)
    {L : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    {N : Dᵇc(Z.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    {P : Dᵇc(T.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (M : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (u : L ⟶ (boundedConstructibleUpperStar _ ℓ j).obj M)
    (v : N ≅ (boundedConstructibleUpperStar _ ℓ i).obj M)
    (r : (boundedConstructibleUpperStar _ ℓ a).obj L ⟶ P)
    (s : P ⟶ (boundedConstructibleUpperStar _ ℓ b).obj N)
    (hu : (boundedConstructibleUpperStar _ ℓ a).map u ≫
        (boundedConstructiblePullbackSquareComparison _ ℓ sq.toCommSq.flip).hom.app M ≫
        (boundedConstructibleUpperStar _ ℓ b).map v.inv = r ≫ s)
    (g : (boundedConstructibleLowerShriek ℓ j).obj L ⟶ M)
    (h : (boundedConstructibleLowerShriek ℓ b).obj P ⟶ N)
    (hg : g = (boundedConstructibleLowerShriek ℓ j).map u ≫ (openAdjunction j).counit.app M)
    (hh : h = (boundedConstructibleLowerShriek ℓ b).map s ≫ (openAdjunction b).counit.app N) :
    (boundedConstructibleUpperStar _ ℓ i).map g =
      (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).app L ≫
        (boundedConstructibleLowerShriek ℓ b).map r ≫ h ≫ v.hom := by
  have hn := (openAdjunction (ℓ := ℓ) b).counit.naturality v.inv
  simp only [Functor.comp_map, Functor.id_map] at hn
  rw [hg, hh, ← cancel_mono v.inv, Functor.map_comp, openCounit_baseChange (ℓ := ℓ) sq]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).naturality u,
    ← hn]
  simp only [← Functor.map_comp_assoc]
  rw [hu]

-- Infer the specialized types from the same pullback and monoidal data.
set_option linter.defProp false in
private def map_openCounit_comp_units (sq : IsPullback a b j i) :=
  map_openCounit_comp (ℓ := ℓ) sq
    (L := 𝟙_ _) (N := 𝟙_ _) (P := 𝟙_ _) (𝟙_ _)
    (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ j)).hom
    (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ i))
    (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ a)).inv
    (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ b)).hom

set_option linter.defProp false in
private def map_openCounit_comp_units_coherent (sq : IsPullback a b j i) :=
  map_openCounit_comp_units (ℓ := ℓ) sq (by
    rw [← cancel_mono (Functor.Monoidal.εIso
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ b)).inv]
    simp only [boundedConstructiblePullbackSquareComparison_hom_app, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    rw [boundedConstructibleUpperStarComp_hom_app_unit,
      upperStarUnit_eqToHom (ℓ := ℓ) sq.w,
      ← boundedConstructibleUpperStarComp_hom_app_unit ℓ a j,
      Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ a).map_id,
      Category.id_comp])

/-- Open extension of the unit and its map to the ambient unit commute with base change. -/
theorem openUnitCounit_baseChange (sq : IsPullback a b j i) :
    (boundedConstructibleUpperStar _ ℓ i).map (openUnitCounit ℓ j) =
      (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).app (𝟙_ _) ≫
        (boundedConstructibleLowerShriek ℓ b).map
          (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ a)).inv ≫
        openUnitCounit ℓ b ≫
        (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ i)).hom := by
  exact map_openCounit_comp_units_coherent (ℓ := ℓ) sq
    (openUnitCounit ℓ j) (openUnitCounit ℓ b)
    (openUnitCounit_def ℓ j) (openUnitCounit_def ℓ b)

end OpenBaseChange

/-- The unit counit for extension by zero is compatible with pullback. -/
def OpenUnitCounitBaseChangeStatement (ℓ : ℕ) [Fact ℓ.Prime]
    (k : Type u) [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    (X Y Z T : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] [IsSeparated T.hom] : Prop :=
  ∀ (a : T ⟶ X) (b : T ⟶ Z) (j : X ⟶ Y) (i : Z ⟶ Y)
    [IsOpenImmersion j.left] [IsOpenImmersion b.left] (sq : IsPullback a b j i),
    (boundedConstructibleUpperStar _ ℓ i).map (openUnitCounit ℓ j) =
      (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).app (𝟙_ _) ≫
        (boundedConstructibleLowerShriek ℓ b).map
          (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ a)).inv ≫
        openUnitCounit ℓ b ≫
        (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ i)).hom

theorem openUnitCounitBaseChangeStatement (T : Over (Spec (.of k)))
    [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] [IsSeparated T.hom] :
    OpenUnitCounitBaseChangeStatement ℓ k X Y Z T := by
  intro a b j i _ _ sq
  exact openUnitCounit_baseChange sq

#check OpenUnitCounitBaseChangeStatement

end AlgebraicGeometry.ProEtale.CondensedRing
