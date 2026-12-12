import Langlands.Geometry.RestrictSupportClass
import WeilConjectures.TraceFormula.TraceClassDiagonal

/-! # The trace class on an open in the support -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

attribute [-instance] ModuleObjectRingedComparison.coefficientMonoid
attribute [local instance 4000]
  GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
  CategoryTheory.Mod.instAbelian
attribute [local instance 5000] AlgebraicGeometry.ProEtale.sheafMonoidalCategory
attribute [local instance] boundedConstructibleBraiding

namespace Correspondence

/-- Diagonal base change carries the map given by extension from the open to the
corresponding map on the fixed locus, expressed in terms of the two unit isomorphisms. -/
private theorem diagonalBaseChange_open
    {A A' B B' D E : Type*} [Category* A] [Category* A'] [Category* B]
    [Category* B'] [Category* D] [Category* E]
    {S' : A' ⥤ E} {S : A ⥤ E} {Q : E ⥤ D} {J : A' ⥤ A}
    {I : A ⥤ B} {I' : A' ⥤ B'} {D' : B' ⥤ D} {D₀ : B ⥤ D} {G : B' ⥤ B}
    (bc' : S' ⋙ Q ≅ I' ⋙ D') (bc : S ⋙ Q ≅ I ⋙ D₀)
    (supportComp : S' ≅ J ⋙ S) (fixedComp : D' ≅ G ⋙ D₀)
    {U' : A'} {U : A} {V' : B'} {V : B}
    (eJ : J.obj U' ⟶ U) (eG : G.obj V' ⟶ V)
    (unit' : V' ≅ I'.obj U') (unit : V ≅ I.obj U)
    (bcOpen : I.obj (J.obj U') ⟶ G.obj (I'.obj U'))
    (paste : bc'.hom.app U' ≫ fixedComp.hom.app (I'.obj U') =
      Q.map (supportComp.hom.app U') ≫ bc.hom.app (J.obj U') ≫ D₀.map bcOpen)
    (openCounit : I.map eJ = bcOpen ≫ G.map unit'.inv ≫ eG ≫ unit.hom) :
    D'.map unit'.hom ≫ bc'.inv.app U' ≫
        Q.map (supportComp.hom.app U') ≫ Q.map (S.map eJ) =
      fixedComp.hom.app V' ≫ D₀.map eG ≫ D₀.map unit.hom ≫ bc.inv.app U := by
  have hbc := bc.hom.naturality eJ
  have hfixed := fixedComp.hom.naturality unit'.hom
  dsimp only [Functor.comp_map] at hbc hfixed
  have hprefix :
      Q.map (supportComp.hom.app U') ≫ Q.map (S.map eJ) =
        bc'.hom.app U' ≫ fixedComp.hom.app (I'.obj U') ≫
          D₀.map (G.map unit'.inv ≫ eG ≫ unit.hom) ≫ bc.inv.app U := by
    rw [reassoc_of% paste, ← D₀.map_comp_assoc, ← openCounit, ← reassoc_of% hbc,
      Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    rw [Category.comp_id]
  rw [hprefix, Iso.inv_hom_id_app_assoc, reassoc_of% hfixed,
    ← D₀.map_comp_assoc, ← G.map_comp_assoc, Iso.hom_inv_id,
    G.map_id, Category.id_comp, D₀.map_comp_assoc]

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom]
  {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
  {c : Correspondence ℓ K} {W : c.C.left.Opens}

private def normalizedDiagonalSpecialization (F : c.FixedLocus) :
    (boundedConstructibleLowerShriek ℓ F.d).obj (𝟙_ _) ⟶ dualizingComplex' ℓ X :=
  (boundedConstructibleLowerShriek ℓ F.d).map
      (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ F.ι)).hom ≫
    diagonalSpecialization F

set_option maxHeartbeats 1000000 in
private theorem normalizedDiagonalSpecialization_restrictSupport
    (F : c.FixedLocus) (G : (c.restrictSupport W).FixedLocus) :
    normalizedDiagonalSpecialization G =
      (boundedConstructibleLowerShriekCompOfEq ℓ
          (F.restrictSupportMap_d G)).hom.app (𝟙_ _) ≫
        (boundedConstructibleLowerShriek ℓ F.d).map (openUnitCounit ℓ (F.restrictSupportMap G)) ≫
        normalizedDiagonalSpecialization F := by
  let j : (c.restrictSupport W).C ⟶ c.C := c.supportOpenInclusion W
  let _ : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion W.ι)
  let g := F.restrictSupportMap G
  have sq : IsPullback G.ι g j F.ι := F.isPullback_restrictSupportMap G
  have hs : j ≫ c.support = (c.restrictSupport W).support := (c.restrictSupport_support W).symm
  have hd : g ≫ F.d = G.d := F.restrictSupportMap_d G
  have hPaste := boundedConstructibleLowerShriekBaseChange_padicAlgCl_paste_vert_of_eq ℓ
    G.isPullback sq F.isPullback hd hs (𝟙_ _)
  have hOpen := openUnitCounit_baseChange (ℓ := ℓ) sq
  have hPrefix := diagonalBaseChange_open G.lowerShriekBaseChangeIso F.lowerShriekBaseChangeIso
    (boundedConstructibleLowerShriekCompOfEq ℓ hs)
    (boundedConstructibleLowerShriekCompOfEq ℓ hd)
    (openUnitCounit ℓ j) (openUnitCounit ℓ g)
    (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ G.ι))
    (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ F.ι))
    ((boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).app (𝟙_ _))
    hPaste hOpen
  have hClass :
      (c.restrictSupport W).supportedClass =
        (boundedConstructibleLowerShriekCompOfEq ℓ hs).hom.app (𝟙_ _) ≫
          (boundedConstructibleLowerShriek ℓ c.support).map (openUnitCounit ℓ j) ≫
          c.supportedClass := c.supportedClass_restrictSupport W
  unfold normalizedDiagonalSpecialization diagonalSpecialization
  simp only [hClass, Functor.map_comp, Category.assoc, reassoc_of% hPrefix]
  rfl

private theorem traceClass_eq_normalizedDiagonalSpecialization (F : c.FixedLocus) :
    c.traceClass F =
      (boundedConstructibleUpperShriekAdjunction ℓ F.d).homEquiv _ _
        (normalizedDiagonalSpecialization F) ≫ (dualizingComplexComp ℓ F.d).hom := by
  rw [traceClass_eq_homEquiv, normalizedDiagonalSpecialization,
    Adjunction.homEquiv_naturality_left, Category.assoc]

set_option maxHeartbeats 1000000 in
private theorem homEquiv_normalizedDiagonalSpecialization
    (F : c.FixedLocus) (G : (c.restrictSupport W).FixedLocus) :
    (boundedConstructibleUpperShriekAdjunction ℓ G.d).homEquiv _ _
        (normalizedDiagonalSpecialization G) ≫
      (boundedConstructibleUpperShriekCompOfEq ℓ (F.restrictSupportMap_d G)).hom.app
        (dualizingComplex' ℓ X) =
    (boundedConstructibleUpperShriekUnitIso_padicAlgCl ℓ (F.restrictSupportMap G)).inv ≫
      (boundedConstructibleUpperShriek ℓ (F.restrictSupportMap G)).map
        ((boundedConstructibleUpperShriekAdjunction ℓ F.d).homEquiv _ _
          (normalizedDiagonalSpecialization F)) := by
  let g := F.restrictSupportMap G
  have hd : g ≫ F.d = G.d := F.restrictSupportMap_d G
  let a := boundedConstructibleUpperShriekAdjunction ℓ g
  let b := boundedConstructibleUpperShriekAdjunction ℓ F.d
  let b' := boundedConstructibleUpperShriekAdjunction ℓ G.d
  let e := boundedConstructibleLowerShriekCompOfEq ℓ hd
  have hmate :
      b'.homEquiv _ _ (normalizedDiagonalSpecialization G) ≫
        (boundedConstructibleUpperShriekCompOfEq ℓ hd).hom.app
          (dualizingComplex' ℓ X) =
      (a.comp b).homEquiv _ _
        (e.inv.app (𝟙_ _) ≫ normalizedDiagonalSpecialization G) := by
    rw [boundedConstructibleUpperShriekCompOfEq_eq, conjugateIsoEquiv_apply_hom, Iso.symm_hom]
    exact Adjunction.homEquiv_comp_conjugateEquiv_app b' (a.comp b) e.inv _
  have hunit : a.homEquiv _ _ (openUnitCounit ℓ g) =
      (boundedConstructibleUpperShriekUnitIso_padicAlgCl ℓ g).inv := by
    apply (a.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, openUnitCounit_eq_exceptionalCounit]
    exact (a.homEquiv_counit _ _ _).symm
  change b'.homEquiv _ _ (normalizedDiagonalSpecialization G) ≫
      (boundedConstructibleUpperShriekCompOfEq ℓ hd).hom.app (dualizingComplex' ℓ X) =
    (boundedConstructibleUpperShriekUnitIso_padicAlgCl ℓ g).inv ≫
      (boundedConstructibleUpperShriek ℓ g).map
        (b.homEquiv _ _ (normalizedDiagonalSpecialization F))
  rw [hmate, normalizedDiagonalSpecialization_restrictSupport F G]
  change (a.comp b).homEquiv _ _
      (e.inv.app (𝟙_ _) ≫ e.hom.app (𝟙_ _) ≫
        (boundedConstructibleLowerShriek ℓ F.d).map (openUnitCounit ℓ g) ≫
        normalizedDiagonalSpecialization F) = _
  rw [Iso.inv_hom_id_app_assoc, Adjunction.comp_homEquiv]
  change a.homEquiv _ _ (b.homEquiv _ _
    ((boundedConstructibleLowerShriek ℓ F.d).map (openUnitCounit ℓ g) ≫
      normalizedDiagonalSpecialization F)) = _
  rw [b.homEquiv_naturality_left, a.homEquiv_naturality_right, hunit]

private theorem dualizingComplexComp_of_comp_eq
    {Y Z : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (a : Y ⟶ Z) (b : Z ⟶ X) {d : Y ⟶ X} (h : a ≫ b = d) :
    (boundedConstructibleUpperShriekCompOfEq ℓ h).hom.app (dualizingComplex' ℓ X) ≫
      (boundedConstructibleUpperShriek ℓ a).map (dualizingComplexComp ℓ b).hom ≫
      (dualizingComplexComp ℓ a).hom = (dualizingComplexComp ℓ d).hom := by
  subst d
  rw [boundedConstructibleUpperShriekCompOfEq, eqToIso_refl, Iso.refl_trans]
  rw [← cancel_epi (dualizingComplexComp ℓ (a ≫ b)).inv, ← Category.assoc,
    ← dualizingComplexComp_inv_comp]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id]
  rw [(boundedConstructibleUpperShriek ℓ a).map_id, Category.id_comp, Iso.inv_hom_id]

/-- The trace class of a correspondence restricts to the trace class over an open in its support. -/
abbrev TraceClassRestrictSupportStatement
    {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom]
    {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    {c : Correspondence ℓ K} {W : c.C.left.Opens}
    (F : c.FixedLocus) (G : (c.restrictSupport W).FixedLocus) : Prop :=
  (c.traceClass F).restrict (F.restrictSupportMap G) = (c.restrictSupport W).traceClass G

set_option maxHeartbeats 1000000 in
theorem traceClass_restrictSupport (F : c.FixedLocus) (G : (c.restrictSupport W).FixedLocus) :
    TraceClassRestrictSupportStatement F G := by
  have hadj := homEquiv_normalizedDiagonalSpecialization F G
  have hdual := dualizingComplexComp_of_comp_eq (ℓ := ℓ)
    (F.restrictSupportMap G) F.d (F.restrictSupportMap_d G)
  unfold TraceClassRestrictSupportStatement
  rw [traceClass_eq_normalizedDiagonalSpecialization F,
    traceClass_eq_normalizedDiagonalSpecialization G]
  simp only [BorelMooreSection.restrict, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hadj, hdual]

private theorem restrict_eq_of_point_eq {Y : Over (Spec (.of k))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    {a b : point k ⟶ Y} [IsOpenImmersion a.left] [IsOpenImmersion b.left]
    (h : a = b) (α : BorelMooreSection ℓ Y) : α.restrict a = α.restrict b := by
  subst b
  rfl

/-- Local terms at a rational fixed point agree for the original and restricted supports
when the point is open in both fixed loci. -/
theorem localTerm_liftPoint_restrictSupport (F : c.FixedLocus)
    (G : (c.restrictSupport W).FixedLocus) {y : c.FixedRationalPoints}
    {z : RationalPoint (c.restrictSupport W).C} (hz : z ≫ c.supportOpenInclusion W = y.1)
    (hz' : z ≫ (c.restrictSupport W).c₁ = z ≫ (c.restrictSupport W).c₂)
    [IsOpenImmersion (F.liftPoint y.1 y.2).left] [IsOpenImmersion (G.liftPoint z hz').left] :
    (c.traceClass F).localTerm (F.liftPoint y.1 y.2) =
      ((c.restrictSupport W).traceClass G).localTerm (G.liftPoint z hz') := by
  let g := F.restrictSupportMap G
  let _ : IsOpenImmersion g.left :=
    inferInstanceAs (IsOpenImmersion (F.restrictSupportMap G).left)
  let _ : IsOpenImmersion ((G.liftPoint z hz') ≫ g).left :=
    inferInstanceAs (IsOpenImmersion ((G.liftPoint z hz').left ≫ g.left))
  have hr : (c.traceClass F).restrict g = (c.restrictSupport W).traceClass G :=
    traceClass_restrictSupport F G
  have hp := (BorelMooreSection.restrict_comp (G.liftPoint z hz') g (c.traceClass F)).trans
    (restrict_eq_of_point_eq (F.liftPoint_restrictSupportMap G hz hz') (c.traceClass F))
  rw [hr] at hp
  rw [BorelMooreSection.localTerm_point, BorelMooreSection.localTerm_point, hp]

end Correspondence

end AlgebraicGeometry.ProEtale.CondensedRing
