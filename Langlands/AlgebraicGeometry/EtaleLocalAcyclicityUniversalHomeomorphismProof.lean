import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport
import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityGerm
import Langlands.AlgebraicGeometry.StrictLocalizationUniversalHomeomorphism
import WeilConjectures.AlgebraicGeometry.EtaleSheafHExtDerivedComparison
import WeilConjectures.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.BaseChange
import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.DegreeZero
import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.StrictlyHenselianUnit
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.TopologicalInvariance

/-! # Topological invariance of relative local acyclicity -/

universe u

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Etale

namespace Langlands.AlgebraicGeometry

private noncomputable abbrev strictPoint
    {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    Spec (.of Ω) ⟶ Scheme.strictHenselizationScheme x :=
  Spec.map (CommRingCat.ofHom (Scheme.strictHenselizationRingPointEvaluation x))

private theorem strictMap_structural
    {X S : Scheme.{u}} (f : X ⟶ S) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ X) :
    localAcyclicityStrictMap f x ≫ Scheme.strictHenselizationStructuralMap (x ≫ f) =
      Scheme.strictHenselizationStructuralMap x ≫ f :=
  (existsUnique_localAcyclicityStrictMap f x).choose_spec.1.1

private theorem strictMap_point
    {X S : Scheme.{u}} (f : X ⟶ S) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ X) :
    strictPoint x ≫ localAcyclicityStrictMap f x = strictPoint (x ≫ f) :=
  (existsUnique_localAcyclicityStrictMap f x).choose_spec.1.2

private theorem strictCongr_structural
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {x y : Spec (.of Ω) ⟶ S} (e : x = y) :
    eqToHom (congrArg Scheme.strictHenselizationScheme e) ≫
      Scheme.strictHenselizationStructuralMap y = Scheme.strictHenselizationStructuralMap x := by
  subst y
  simp

private theorem strictCongr_point
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {x y : Spec (.of Ω) ⟶ S} (e : x = y) :
    strictPoint x ≫ eqToHom (congrArg Scheme.strictHenselizationScheme e) = strictPoint y := by
  subst y
  simp

private noncomputable def strictAssocIso
    {Z W S : Scheme.{u}} (ρ : Z ⟶ W) (h : W ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Z) :
    Scheme.strictHenselizationScheme (z ≫ (ρ ≫ h)) ≅
      Scheme.strictHenselizationScheme ((z ≫ ρ) ≫ h) :=
  eqToIso (congrArg Scheme.strictHenselizationScheme (Category.assoc z ρ h).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem strictMap_comp
    {Z W S : Scheme.{u}} (ρ : Z ⟶ W) (h : W ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Z) :
    localAcyclicityStrictMap (ρ ≫ h) z ≫ (strictAssocIso ρ h z).hom =
      localAcyclicityStrictMap ρ z ≫ localAcyclicityStrictMap h (z ≫ ρ) := by
  let e := strictAssocIso ρ h z
  let kZ := localAcyclicityStrictMap (ρ ≫ h) z
  let kW := localAcyclicityStrictMap h (z ≫ ρ)
  let r := localAcyclicityStrictMap ρ z
  have hbase : e.inv ≫ Scheme.strictHenselizationStructuralMap (z ≫ (ρ ≫ h)) =
      Scheme.strictHenselizationStructuralMap ((z ≫ ρ) ≫ h) :=
    strictCongr_structural (Category.assoc z ρ h)
  have hpoint : strictPoint ((z ≫ ρ) ≫ h) ≫ e.inv = strictPoint (z ≫ (ρ ≫ h)) :=
    strictCongr_point (Category.assoc z ρ h)
  have heq : kZ = r ≫ kW ≫ e.inv := by
    refine (existsUnique_localAcyclicityStrictMap (ρ ≫ h) z).unique
      ⟨strictMap_structural (ρ ≫ h) z, strictMap_point (ρ ≫ h) z⟩ ⟨?_, ?_⟩
    · rw [Category.assoc, Category.assoc, hbase, strictMap_structural h (z ≫ ρ),
        ← Category.assoc, strictMap_structural ρ z, Category.assoc]
    · change strictPoint z ≫ r ≫ kW ≫ e.inv = strictPoint (z ≫ (ρ ≫ h))
      rw [reassoc_of% (strictMap_point ρ z), reassoc_of% (strictMap_point h (z ≫ ρ)), hpoint]
  exact (e.eq_comp_inv (f := r ≫ kW)).1 (heq.trans (Category.assoc r kW e.inv).symm)

private theorem isIso_iff_of_comp_eq_comp {C : Type*} [Category C] {A B D E : C}
    {f : A ⟶ B} {g : D ⟶ E} {i : B ⟶ E} {j : A ⟶ D}
    (hi : IsIso i) (hj : IsIso j) (w : f ≫ i = j ≫ g) :
    IsIso f ↔ IsIso g := by
  rw [← isIso_comp_right_iff f i, w, isIso_comp_left_iff j g]

private theorem isIso_sections_iff
    {VZ VW LZ LW : Scheme.{u}} {pZ : VZ ⟶ LZ} {pW : VW ⟶ LW}
    {b : VZ ⟶ VW} {r : LZ ⟶ LW} [IsUniversalHomeomorphism b] [IsUniversalHomeomorphism r]
    (sq : CommSq pZ b r pW)
    (FW : Sheaf LW.smallEtaleTopology AddCommGrpCat.{u + 1})
    (FZ : Sheaf LZ.smallEtaleTopology AddCommGrpCat.{u + 1})
    (c : (upperStar AddCommGrpCat.{u + 1} r).obj FW ≅ FZ) :
    IsIso (globalSectionsUpperStarMap AddCommGrpCat.{u + 1} pZ FZ) ↔
      IsIso (globalSectionsUpperStarMap AddCommGrpCat.{u + 1} pW FW) := by
  let ΓZ := Sheaf.Γ LZ.smallEtaleTopology AddCommGrpCat.{u + 1}
  let ΓVZ := Sheaf.Γ VZ.smallEtaleTopology AddCommGrpCat.{u + 1}
  let e := ΓVZ.mapIso ((squareUpperStarIso AddCommGrpCat.{u + 1} sq).app FW)
  let c₀ := ΓZ.mapIso c
  let c₁ := ΓVZ.mapIso ((upperStar AddCommGrpCat.{u + 1} pZ).mapIso c)
  have hsq := globalSectionsUpperStarMap_comp_squareUpperStarIso AddCommGrpCat.{u + 1} sq FW
  have hnat := globalSectionsUpperStarMap_naturality pZ c.hom
  have hb : IsIso (globalSectionsUpperStarMap AddCommGrpCat.{u + 1} b
      ((upperStar AddCommGrpCat.{u + 1} pW).obj FW)) :=
    isIso_globalSectionsUpperStarMap_addCommGrpCat_of_isUniversalHomeomorphism b _
  have hr : IsIso (globalSectionsUpperStarMap AddCommGrpCat.{u + 1} r FW) :=
    isIso_globalSectionsUpperStarMap_addCommGrpCat_of_isUniversalHomeomorphism r _
  exact ((isIso_iff_of_comp_eq_comp (IsIso.comp_isIso' hb e.isIso_hom) hr hsq).trans
    (isIso_iff_of_comp_eq_comp c₁.isIso_hom c₀.isIso_hom hnat.symm)).symm

private noncomputable abbrev singleCohomology (X : Scheme.{u}) (q : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
  DerivedCategory.singleFunctor _ 0 ⋙ cohomology AddCommGrpCat.{u + 1} X (q : ℤ)

private theorem isZero_singleCohomology_iff
    {X Y : Scheme.{u}} (b : X ⟶ Y) [IsUniversalHomeomorphism b]
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (e : F ≅ (upperStar AddCommGrpCat.{u + 1} b).obj G) (q : ℕ) :
    IsZero ((singleCohomology X q).obj F) ↔ IsZero ((singleCohomology Y q).obj G) := by
  obtain ⟨eX⟩ := Scheme.nonempty_sheafH_extDerivedIso X q
  obtain ⟨eY⟩ := Scheme.nonempty_sheafH_extDerivedIso Y q
  let et : AddCommGrpCat.of (Sheaf.H G q) ≅
      AddCommGrpCat.of (Sheaf.H ((upperStar AddCommGrpCat.{u + 1} b).obj G) q) :=
    (cohomologyEquiv b G q).toAddCommGrpIso
  exact ((eX.app F).symm ≪≫ (Sheaf.functorH X.smallEtaleTopology q).mapIso e ≪≫
    et.symm ≪≫ eY.app G).isZero_iff

private abbrev localAcyclicityTest
    {X S : Scheme.{u}} (f : X ⟶ S) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ X) {K : Type u} [Field K] [IsAlgClosed K]
    (t : Spec (.of K) ⟶ Scheme.strictHenselizationScheme (x ≫ f))
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) : Prop :=
  IsIso (localAcyclicityAlpha f x t G) ∧
    ∀ q : ℕ, 0 < q → IsZero ((singleCohomology (localAcyclicityFiber f x t) q).obj
      ((upperStar AddCommGrpCat.{u + 1}
        (pullback.fst (localAcyclicityStrictMap f x) t ≫
          Scheme.strictHenselizationStructuralMap x)).obj G))

set_option backward.isDefEq.respectTransparency false in
/-- Relative local acyclicity at a geometric point is preserved and reflected by a
universal homeomorphism of the source and inverse image of the coefficients. -/
theorem locallyAcyclicUniversalHomeomorphism :
    LocallyAcyclicUniversalHomeomorphismStatement.{u} := by
  intro Z W S ρ _ h Ω _ _ z G
  let w := z ≫ ρ
  let e := strictAssocIso ρ h z
  let r := localAcyclicityStrictMap ρ z
  let kZ := localAcyclicityStrictMap (ρ ≫ h) z
  let kW := localAcyclicityStrictMap h w
  let aZ := Scheme.strictHenselizationStructuralMap z
  let aW := Scheme.strictHenselizationStructuralMap w
  let GZ := (upperStar AddCommGrpCat.{u + 1} ρ).obj G
  let FZ := (upperStar AddCommGrpCat.{u + 1} aZ).obj GZ
  let FW := (upperStar AddCommGrpCat.{u + 1} aW).obj G
  have strictSq : IsPullback r aZ aW ρ :=
    Scheme.isPullback_strictHenselization_of_isUniversalHomeomorphism ρ z r
      (strictMap_structural ρ z) (strictMap_point ρ z)
  have : IsUniversalHomeomorphism r := IsUniversalHomeomorphism.of_isPullback strictSq.flip
  let c : (upperStar AddCommGrpCat.{u + 1} r).obj FW ≅ FZ :=
    (squareUpperStarIso AddCommGrpCat.{u + 1} strictSq.toCommSq.flip).app G
  have testIff (K : Type u) [Field K] [IsAlgClosed K]
      (t : Spec (.of K) ⟶ Scheme.strictHenselizationScheme (z ≫ (ρ ≫ h))) :
      localAcyclicityTest (ρ ≫ h) z t GZ ↔ localAcyclicityTest h w (t ≫ e.hom) G := by
    let t' := t ≫ e.hom
    let pZ := pullback.fst kZ t
    let pW := pullback.fst kW t'
    have outer : IsPullback (pullback.snd kZ t) pZ t' (r ≫ kW) := by
      refine (IsPullback.of_hasPullback kZ t).flip.of_iso
        (Iso.refl _) (Iso.refl _) (Iso.refl _) e (by simp) (by simp [pZ]) (by simp [t']) ?_
      simpa only [Iso.refl_hom, Category.id_comp] using strictMap_comp ρ h z
    obtain ⟨b, fiberSq⟩ : ∃ b : localAcyclicityFiber (ρ ≫ h) z t ⟶
        localAcyclicityFiber h w t', IsPullback pZ b r pW :=
      ⟨_, (outer.of_right' (IsPullback.of_hasPullback kW t').flip).flip⟩
    have : IsUniversalHomeomorphism b := IsUniversalHomeomorphism.of_isPullback fiberSq
    have hz := isIso_localAcyclicityAlpha_iff_isIso_globalSectionsUpperStarMap (ρ ≫ h) z t GZ
    have hw := isIso_localAcyclicityAlpha_iff_isIso_globalSectionsUpperStarMap h w t' G
    have hzero := hz.trans ((isIso_sections_iff fiberSq.toCommSq FW FZ c).trans hw.symm)
    let coeffIso := ((squareUpperStarIso AddCommGrpCat.{u + 1}
      (fiberSq.toCommSq.horiz_comp strictSq.toCommSq.flip)).app G).symm
    exact and_congr hzero
      (forall_congr' fun q ↦ forall_congr' fun _ ↦ isZero_singleCohomology_iff b coeffIso q)
  constructor
  · intro ac K _ _ t
    let t₀ := t ≫ e.inv
    have ht : t₀ ≫ e.hom = t := by simp [t₀, Category.assoc]
    change localAcyclicityTest h w t G
    rw [← ht]
    exact (testIff K t₀).1 (ac K t₀)
  · intro ac K _ _ t
    exact (testIff K t).2 (ac K (t ≫ e.hom))

end Langlands.AlgebraicGeometry
