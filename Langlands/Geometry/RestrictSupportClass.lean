import Langlands.Geometry.OpenSupportTrace
import Langlands.Geometry.RestrictSupportFixedLocus
import WeilConjectures.PoincareDuality.ProjectionFormulaOpenImmersion
import WeilConjectures.TraceFormula.SourceExchangeTest

/-! # The class of a correspondence on an open in its support -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem projectionComparison_comp_unitCounit {C D : Type*}
    [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.LaxMonoidal] (M : D) :
    adj.projectionComparison (𝟙_ C) M ≫
        (L.map (Functor.LaxMonoidal.ε R) ≫ adj.counit.app (𝟙_ D)) ▷ M ≫
        (λ_ M).hom =
      L.map (λ_ (R.obj M)).hom ≫ adj.counit.app M := by
  rw [comp_whiskerRight, Category.assoc, ← adj.projectionComparison_natural_left_assoc]
  change _ = (adj.homEquiv _ M).symm (λ_ (R.obj M)).hom
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, ← Category.assoc (adj.projectionComparison _ _),
    adj.homEquiv_naturality_right, adj.homEquiv_naturality_right,
    Adjunction.projectionComparison, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc]
  simp only [Functor.id_obj]
  rw [← comp_whiskerRight_assoc (adj.unit.app (R.obj (𝟙_ D))),
    adj.right_triangle_components, id_whiskerRight (R.obj (𝟙_ D)) (R.obj M)]
  rw [Category.id_comp (Functor.LaxMonoidal.μ R (𝟙_ D) M ≫ R.map (λ_ M).hom)]
  exact (Functor.LaxMonoidal.left_unitality R M).symm

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

attribute [-instance] ModuleObjectRingedComparison.coefficientMonoid
attribute [local instance 4000]
  GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
  CategoryTheory.Mod.instAbelian
attribute [local instance 5000] AlgebraicGeometry.ProEtale.sheafMonoidalCategory
attribute [local instance] boundedConstructibleBraiding

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]
  {C' C : Over (Spec (.of k))}
  [LocallyOfFiniteType C'.hom] [QuasiCompact C'.hom] [IsSeparated C'.hom]
  [LocallyOfFiniteType C.hom] [QuasiCompact C.hom] [IsSeparated C.hom]

set_option maxHeartbeats 600000 in
private theorem open_leftProjection_comp_counit (j : C' ⟶ C) [IsOpenImmersion j.left]
    (M : Dᵇc(C.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    Verdier.leftProjection (boundedConstructibleExceptionalProjection ℓ j) M (𝟙_ _) ≫
        (boundedConstructibleLowerShriek ℓ j).map
          ((ρ_ ((boundedConstructibleUpperStar _ ℓ j).obj M)).hom ≫
            (boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j).inv.app M) ≫
        (boundedConstructibleUpperShriekAdjunction ℓ j).counit.app M =
      M ◁ openUnitCounit ℓ j ≫ (ρ_ M).hom := by
  let L := boundedConstructibleLowerShriek ℓ j
  let J := boundedConstructibleUpperShriekAdjunction ℓ j
  let R := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ j
  let E := boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl ℓ j
  let A := boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
    (Profinite.padicAlgClRingObj ℓ) ℓ j
  let I := boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j
  have hI : I = conjugateIsoEquiv J A E.symm := rfl
  have hcounit (N : Dᵇc(C.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
      L.map (I.inv.app N) ≫ J.counit.app N =
        E.hom.app (R.obj N) ≫ A.counit.app N := by
    rw [hI, conjugateIsoEquiv_apply_inv]
    exact conjugateEquiv_counit A J E.hom N
  have hunit : openUnitCounit ℓ j =
      E.hom.app (𝟙_ _) ≫
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ j).map
          (Functor.LaxMonoidal.ε R) ≫ A.counit.app (𝟙_ _)) := by
    rw [openUnitCounit_eq_exceptionalCounit]
    change L.map ((Functor.LaxMonoidal.ε R) ≫ I.inv.app (𝟙_ _)) ≫ _ = _
    rw [Functor.map_comp, Category.assoc, hcounit, E.hom.naturality_assoc]
  have hprojection :
      boundedConstructibleExceptionalProjectionMorphism ℓ j (𝟙_ _) M ≫
          L.map (λ_ (R.obj M)).hom ≫
          L.map (I.inv.app M) ≫ J.counit.app M =
        openUnitCounit ℓ j ▷ M ≫ (λ_ M).hom := by
    have hp := boundedConstructibleExceptionalProjectionMorphism_comp_projectionComparison
      ℓ j (𝟙_ _) M
    change _ ≫ E.hom.app _ ≫ A.projectionComparison (𝟙_ _) M = E.hom.app _ ▷ M at hp
    rw [hcounit, E.hom.naturality_assoc, ← projectionComparison_comp_unitCounit A M,
      reassoc_of% hp, hunit]
    simp only [comp_whiskerRight, Category.assoc]
    rfl
  simp only [Verdier.leftProjection, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, braiding_rightUnitor]
  change (β_ M (L.obj (𝟙_ _))).hom ≫
    (boundedConstructibleExceptionalProjectionMorphism ℓ j (𝟙_ _) M ≫
      L.map (λ_ (R.obj M)).hom ≫ L.map (I.inv.app M) ≫ J.counit.app M) = _
  rw [hprojection, ← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor M]

variable {Z : Over (Spec (.of k))}
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

set_option maxHeartbeats 800000 in
private theorem classEquiv_open_comp (j : C' ⟶ C) [IsOpenImmersion j.left] (s : C ⟶ Z)
    (M N : Dᵇc(Z.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (w : (boundedConstructibleUpperStar _ ℓ s).obj M ⟶
      (boundedConstructibleUpperShriek ℓ s).obj N) :
    (Verdier.correspondenceClassEquiv (boundedConstructibleUpperShriekAdjunction ℓ (j ≫ s))
      (boundedConstructibleExceptionalProjection ℓ (j ≫ s)) M N).symm
      ((boundedConstructibleUpperStarComp _ ℓ j s).hom.app M ≫
        (boundedConstructibleUpperStar _ ℓ j).map w ≫
        (boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j).inv.app _ ≫
        (boundedConstructibleUpperShriekComp_padicAlgCl ℓ j s).inv.app N) =
      (boundedConstructibleLowerShriekComp_padicAlgCl ℓ j s).hom.app (𝟙_ _) ≫
        (boundedConstructibleLowerShriek ℓ s).map (openUnitCounit ℓ j) ≫
        (Verdier.correspondenceClassEquiv (boundedConstructibleUpperShriekAdjunction ℓ s)
          (boundedConstructibleExceptionalProjection ℓ s) M N).symm w := by
  let Λ := Profinite.padicAlgClRingObj ℓ
  let R := boundedConstructibleUpperStar Λ ℓ s
  let P := boundedConstructibleUpperStar Λ ℓ j
  let L := boundedConstructibleLowerShriek ℓ s
  let E := boundedConstructibleLowerShriek ℓ j
  let H := boundedConstructibleLowerShriek ℓ (j ≫ s)
  let a := boundedConstructibleUpperShriekAdjunction ℓ s
  let b := boundedConstructibleUpperShriekAdjunction ℓ j
  let d := boundedConstructibleUpperShriekAdjunction ℓ (j ≫ s)
  let I := boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j
  let e := boundedConstructibleLowerShriekComp_padicAlgCl ℓ j s
  let r := boundedConstructibleUpperStarComp Λ ℓ j s
  let t := boundedConstructibleUpperShriekComp_padicAlgCl ℓ j s
  have ht : t = conjugateIsoEquiv d (b.comp a) e.symm := rfl
  have hcounit : H.map (t.inv.app N) ≫ d.counit.app N =
      e.hom.app ((boundedConstructibleUpperShriek ℓ j).obj
        ((boundedConstructibleUpperShriek ℓ s).obj N)) ≫
        L.map (b.counit.app ((boundedConstructibleUpperShriek ℓ s).obj N)) ≫
        a.counit.app N := by
    rw [ht, conjugateIsoEquiv_apply_inv]
    simpa only [Adjunction.comp_counit_app, Functor.comp_obj, Iso.symm_inv]
      using conjugateEquiv_counit (b.comp a) d e.hom N
  have hcombine {V : Dᵇc(C'.left)⟦Λ⟧}
      (v : V ⟶ (boundedConstructibleUpperShriek ℓ j).obj
        ((boundedConstructibleUpperShriek ℓ s).obj N)) :
      e.inv.app V ≫ H.map (v ≫ t.inv.app N) ≫ d.counit.app N =
        L.map (E.map v ≫ b.counit.app _) ≫ a.counit.app N := by
    have hn := e.inv.naturality v
    simp only [Functor.comp_map] at hn
    rw [H.map_comp, Category.assoc, hcounit, ← reassoc_of% hn,
      Iso.inv_hom_id_app_assoc, L.map_comp_assoc]
  have hcoef :
      E.map ((ρ_ (P.obj (R.obj M))).hom ≫ P.map w ≫ I.inv.app _) ≫ b.counit.app _ =
        E.map ((ρ_ (P.obj (R.obj M))).hom ≫ I.inv.app (R.obj M)) ≫
          b.counit.app (R.obj M) ≫ w := by
    rw [I.inv.naturality]
    simp only [Functor.map_comp, Category.assoc]
    have hn := b.counit.naturality w
    simp only [Functor.comp_map, Functor.id_map] at hn
    rw [hn]
  have hopen :
      L.map (Verdier.leftProjection (boundedConstructibleExceptionalProjection ℓ j)
        (R.obj M) (𝟙_ _)) ≫
        L.map (E.map ((ρ_ (P.obj (R.obj M))).hom ≫ P.map w ≫ I.inv.app _) ≫
          b.counit.app _) =
      L.map (R.obj M ◁ openUnitCounit ℓ j) ≫ L.map (ρ_ (R.obj M)).hom ≫ L.map w := by
    rw [hcoef, ← L.map_comp, reassoc_of% (open_leftProjection_comp_counit j (R.obj M))]
    simp only [Functor.map_comp]
  have hp := leftProjection_lowerShriek_comp ℓ j s M (𝟙_ (Dᵇc(C'.left)⟦Λ⟧))
  apply uncurry_injective
  simp only [Verdier.uncurry_correspondenceClassEquiv_symm, uncurry_natural_left,
    Adjunction.homEquiv_counit]
  change _ ≫ H.map (ρ_ _).hom ≫ H.map (r.hom.app M ≫ _) ≫ _ = _
  let v := (ρ_ (P.obj (R.obj M))).hom ≫ P.map w ≫ I.inv.app _
  have hv : (ρ_ (P.obj (R.obj M))).hom ≫ P.map w ≫ I.inv.app _ ≫ t.inv.app N =
      v ≫ t.inv.app N := by simp only [v, Category.assoc]
  rw [← H.map_comp_assoc, ← rightUnitor_naturality_assoc, H.map_comp_assoc,
    reassoc_of% hp]
  simp only [Functor.comp_obj]
  rw [hv, hcombine v, reassoc_of% hopen]
  simp only [Verdier.leftProjection_naturality_assoc]
  rfl

variable {X : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}

private def coefficientOnSupport (s : C ⟶ Z) (p q : Z ⟶ X) {f g : C ⟶ X}
    (hf : s ≫ p = f) (hg : s ≫ q = g)
    (u : (boundedConstructibleUpperStar _ ℓ g).obj K ⟶
      (boundedConstructibleUpperShriek ℓ f).obj K) :
    (boundedConstructibleUpperStar _ ℓ s).obj ((boundedConstructibleUpperStar _ ℓ q).obj K) ⟶
      (boundedConstructibleUpperShriek ℓ s).obj ((boundedConstructibleUpperShriek ℓ p).obj K) :=
  (boundedConstructibleUpperStarComp _ ℓ s q).inv.app K ≫
    eqToHom (by rw [hg]) ≫ u ≫ eqToHom (by rw [hf]) ≫
    (boundedConstructibleUpperShriekComp_padicAlgCl ℓ s p).hom.app K

set_option maxHeartbeats 500000 in
private theorem coefficientOnSupport_open_comp
    (j : C' ⟶ C) [IsOpenImmersion j.left] (s : C ⟶ Z) (p q : Z ⟶ X) {f g : C ⟶ X}
    (hf : s ≫ p = f) (hg : s ≫ q = g)
    (u : (boundedConstructibleUpperStar _ ℓ g).obj K ⟶
      (boundedConstructibleUpperShriek ℓ f).obj K) :
    coefficientOnSupport (j ≫ s) p q (by rw [Category.assoc, hf]) (by rw [Category.assoc, hg])
        ((boundedConstructibleUpperStarComp _ ℓ j g).hom.app K ≫
          (boundedConstructibleUpperStar _ ℓ j).map u ≫
          (boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j).inv.app _ ≫
          (boundedConstructibleUpperShriekComp_padicAlgCl ℓ j f).inv.app K) =
      (boundedConstructibleUpperStarComp _ ℓ j s).hom.app
        ((boundedConstructibleUpperStar _ ℓ q).obj K) ≫
        (boundedConstructibleUpperStar _ ℓ j).map (coefficientOnSupport s p q hf hg u) ≫
        (boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j).inv.app _ ≫
        (boundedConstructibleUpperShriekComp_padicAlgCl ℓ j s).inv.app
          ((boundedConstructibleUpperShriek ℓ p).obj K) := by
  subst f
  subst g
  let Λ := Profinite.padicAlgClRingObj ℓ
  let P := boundedConstructibleUpperStar Λ ℓ j
  let Q := boundedConstructibleUpperShriek ℓ j
  have hl :
      (boundedConstructibleUpperStarComp Λ ℓ (j ≫ s) q).inv.app K ≫
        eqToHom (by rw [Category.assoc]) ≫
        (boundedConstructibleUpperStarComp Λ ℓ j (s ≫ q)).hom.app K =
      (boundedConstructibleUpperStarComp Λ ℓ j s).hom.app
        ((boundedConstructibleUpperStar Λ ℓ q).obj K) ≫
        P.map ((boundedConstructibleUpperStarComp Λ ℓ s q).inv.app K) := by
    have hmap : P.map ((boundedConstructibleUpperStarComp Λ ℓ s q).hom.app K) ≫
        P.map ((boundedConstructibleUpperStarComp Λ ℓ s q).inv.app K) = 𝟙 _ := by
      rw [← P.map_comp, Iso.hom_inv_id_app, P.map_id]
    dsimp only [P] at hmap ⊢
    rw [← cancel_epi ((boundedConstructibleUpperStarComp Λ ℓ (j ≫ s) q).hom.app K)]
    simp only [← Category.assoc]
    rw [boundedConstructibleUpperStarComp_assoc_app Λ ℓ j s q K]
    simp only [Category.assoc, Iso.hom_inv_id_app, hmap, Category.id_comp]
    congr 1
    exact (Category.comp_id _).symm
  have hr :
      (boundedConstructibleUpperShriekComp_padicAlgCl ℓ j (s ≫ p)).inv.app K ≫
        eqToHom (by rw [Category.assoc]) ≫
        (boundedConstructibleUpperShriekComp_padicAlgCl ℓ (j ≫ s) p).hom.app K =
      Q.map ((boundedConstructibleUpperShriekComp_padicAlgCl ℓ s p).hom.app K) ≫
        (boundedConstructibleUpperShriekComp_padicAlgCl ℓ j s).inv.app
          ((boundedConstructibleUpperShriek ℓ p).obj K) := by
    rw [← cancel_epi ((boundedConstructibleUpperShriekComp_padicAlgCl ℓ j (s ≫ p)).hom.app K),
      ← cancel_mono ((boundedConstructibleUpperShriekComp_padicAlgCl ℓ j s).hom.app
        ((boundedConstructibleUpperShriek ℓ p).obj K))]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app]
    rw [boundedConstructibleUpperShriekComp_padicAlgCl_assoc ℓ j s p K]
    simp only [eqToHom_refl, Category.id_comp, Functor.comp_obj]
    congr 1
    exact (Category.comp_id _).symm
  have hn := (boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j).inv.naturality
    ((boundedConstructibleUpperShriekComp_padicAlgCl ℓ s p).hom.app K)
  have hw : coefficientOnSupport s p q rfl rfl u =
      (boundedConstructibleUpperStarComp _ ℓ s q).inv.app K ≫ u ≫
        (boundedConstructibleUpperShriekComp_padicAlgCl ℓ s p).hom.app K := by
    simp only [coefficientOnSupport, eqToHom_refl, Category.id_comp]
  rw [hw]
  simp only [coefficientOnSupport, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hl, hr, ← reassoc_of% hn]

set_option maxHeartbeats 500000 in
private theorem classEquiv_open_comp_of_eq
    (j : C' ⟶ C) [IsOpenImmersion j.left] (s : C ⟶ Z) {s' : C' ⟶ Z}
    (h : j ≫ s = s') (p q : Z ⟶ X) {f g : C ⟶ X} (hf : s ≫ p = f) (hg : s ≫ q = g)
    (u : (boundedConstructibleUpperStar _ ℓ g).obj K ⟶
      (boundedConstructibleUpperShriek ℓ f).obj K) :
    (Verdier.correspondenceClassEquiv (boundedConstructibleUpperShriekAdjunction ℓ s')
      (boundedConstructibleExceptionalProjection ℓ s') _ _).symm
      (coefficientOnSupport s' p q (by rw [← h, Category.assoc, hf])
        (by rw [← h, Category.assoc, hg])
        ((boundedConstructibleUpperStarComp _ ℓ j g).hom.app K ≫
          (boundedConstructibleUpperStar _ ℓ j).map u ≫
          (boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j).inv.app _ ≫
          (boundedConstructibleUpperShriekComp_padicAlgCl ℓ j f).inv.app K)) =
      (boundedConstructibleLowerShriekCompOfEq ℓ h).hom.app (𝟙_ _) ≫
        (boundedConstructibleLowerShriek ℓ s).map (openUnitCounit ℓ j) ≫
        (Verdier.correspondenceClassEquiv (boundedConstructibleUpperShriekAdjunction ℓ s)
          (boundedConstructibleExceptionalProjection ℓ s) _ _).symm
        (coefficientOnSupport s p q hf hg u) := by
  subst s'
  rw [coefficientOnSupport_open_comp j s p q hf hg u]
  simpa only [boundedConstructibleLowerShriekCompOfEq, eqToIso_refl, Iso.refl_trans]
    using classEquiv_open_comp j s _ _ (coefficientOnSupport s p q hf hg u)

namespace Correspondence

/-- The kernel of the restricted correspondence is the original kernel precomposed with
extension by zero of the unit and the open counit. -/
abbrev SupportedClassRestrictSupportStatement {ℓ : ℕ} [Fact ℓ.Prime]
    {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (c : Correspondence ℓ K) (W : c.C.left.Opens) : Prop :=
    let c' := c.restrictSupport W
    let j : c'.C ⟶ c.C := c.supportOpenInclusion W
    letI : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion W.ι)
    let h : j ≫ c.support = c'.support := (c.restrictSupport_support W).symm
    c'.supportedClass =
      (boundedConstructibleLowerShriekCompOfEq ℓ h).hom.app (𝟙_ _) ≫
        (boundedConstructibleLowerShriek ℓ c.support).map (openUnitCounit ℓ j) ≫
        c.supportedClass

set_option maxHeartbeats 700000 in
theorem supportedClass_restrictSupport (c : Correspondence ℓ K) (W : c.C.left.Opens) :
    c.SupportedClassRestrictSupportStatement W := by
  delta SupportedClassRestrictSupportStatement
  intro c' j h
  let _ : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion W.ι)
  have hu : c'.u = (boundedConstructibleUpperStarComp _ ℓ j c.c₂).hom.app K ≫
      (boundedConstructibleUpperStar _ ℓ j).map c.u ≫
      (boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j).inv.app _ ≫
      (boundedConstructibleUpperShriekComp_padicAlgCl ℓ j c.c₁).inv.app K := rfl
  simp only [supportedClass_eq_class_comp_inv, ← Category.assoc]
  congr 1
  simpa only [«class», correspondenceClassEquiv, Equiv.coe_fn_symm_mk, coefficientOnSupport, hu,
    Category.assoc] using
    classEquiv_open_comp_of_eq j c.support h prod.fst prod.snd
      c.support_fst c.support_snd c.u

end Correspondence

end AlgebraicGeometry.ProEtale.CondensedRing
