import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport
import WeilConjectures.AlgebraicGeometry.EtaleSheafHExtDerivedComparison
import WeilConjectures.AlgebraicGeometry.PointedEtaleSectionCone.PointedEtaleSectionConeStalkIso
import WeilConjectures.AlgebraicGeometry.Sites.StrictLocalizationOpenImmersion
import WeilConjectures.AlgebraicGeometry.Strict.Henselization.StrictHenselizationClosedFiberComparison
import WeilConjectures.AlgebraicGeometry.StrictlyHenselianSectionsStalk
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.CohomologyMapComp
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.GlobalSections

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Etale

namespace Langlands.AlgebraicGeometry

private noncomputable abbrev strictPoint {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ X) : Spec (.of Ω) ⟶ Scheme.strictHenselizationScheme x :=
  Spec.map (CommRingCat.ofHom (Scheme.strictHenselizationRingPointEvaluation x))

private theorem strictPointEvaluation_eq {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    CommRingCat.ofHom (Scheme.strictHenselizationPointEvaluation x) =
      Scheme.strictHenselizationEval x := by
  apply (Scheme.isColimitSmallStrictHenselizationCocone x).hom_ext
  intro i
  change (Scheme.smallStrictHenselizationCocone x).ι.app i ≫
    (Scheme.isColimitSmallStrictHenselizationCocone x).desc
      (Scheme.strictHenselizationPointCocone x) = _
  rw [(Scheme.isColimitSmallStrictHenselizationCocone x).fac]
  let n := (Scheme.strictHenselizationAffineInclusion x).obj
    ((equivSmallModel.{u} (Scheme.strictHenselizationNeighbourhoods x)).inverse.obj i.unop)
  change Scheme.Γ.map n.obj.2.left.op ≫ (Scheme.ΓSpecIso (.of Ω)).hom =
    colimit.ι (Scheme.strictHenselizationDiagram x) (op n) ≫ Scheme.strictHenselizationEval x
  exact (Scheme.ι_strictHenselizationEval x n).symm

private noncomputable abbrev strictLocalizationIso {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    Scheme.strictHenselizationScheme x ≅ Scheme.strictLocalization x :=
  Scheme.Spec.mapIso (Scheme.smallStrictHenselizationColimitIso x).symm.op

@[reassoc]
private theorem strictPoint_comp_strictLocalizationIso {X : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    strictPoint x ≫ (strictLocalizationIso x).hom =
      Spec.map (Scheme.strictHenselizationEval x) := by
  have h : strictPoint x =
      Spec.map (Scheme.strictHenselizationEval x) ≫ (strictLocalizationIso x).inv :=
    (Scheme.Spec_map_strictHenselizationRingPointEvaluation x).trans
      (congrArg (fun r ↦ Spec.map r ≫ (strictLocalizationIso x).inv) (strictPointEvaluation_eq x))
  rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
private theorem strictLocalizationIso_comp_toBase {X : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    (strictLocalizationIso x).hom ≫ Scheme.strictLocalizationToBase x =
      Scheme.strictHenselizationStructuralMap x :=
  Scheme.smallStrictHenselizationColimitIso_toBase x

private theorem strictPoint_comp_structuralMap {X : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    strictPoint x ≫ Scheme.strictHenselizationStructuralMap x = x := by
  rw [← strictLocalizationIso_comp_toBase, strictPoint_comp_strictLocalizationIso_assoc]
  exact Scheme.spec_map_strictHenselizationEval_comp_strictLocalizationToBase x

private theorem isIso_strictMap_openImmersion {V X : Scheme.{u}} (j : V ⟶ X)
    [IsOpenImmersion j] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ V) :
    IsIso (localAcyclicityStrictMap j x) := by
  let := Scheme.isIso_strictLocalizationMap_of_isOpenImmersion j x
  let k := (strictLocalizationIso x).hom ≫ Scheme.strictLocalizationMap j x ≫
    (strictLocalizationIso (x ≫ j)).inv
  have hk : k = localAcyclicityStrictMap j x := by
    apply (existsUnique_localAcyclicityStrictMap j x).unique
    · constructor
      · rw [← strictLocalizationIso_comp_toBase (x ≫ j)]
        simp only [k, Category.assoc,
          Iso.inv_hom_id_assoc, Scheme.strictLocalizationMap_comp_strictLocalizationToBase,
          strictLocalizationIso_comp_toBase_assoc]
      · change strictPoint x ≫ k = strictPoint (x ≫ j)
        apply (cancel_mono (strictLocalizationIso (x ≫ j)).hom).1
        simp only [k, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          strictPoint_comp_strictLocalizationIso_assoc, strictPoint_comp_strictLocalizationIso,
          Scheme.spec_map_strictHenselizationEval_comp_strictLocalizationMap]
    · exact (Classical.choose_spec (existsUnique_localAcyclicityStrictMap j x)).1
  rw [← hk]
  dsimp only [k]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_strictLocalRestriction {X : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    IsIso (Classical.choose ((strictLocalSectionCone x).existsUnique_restriction G)) := by
  obtain ⟨hl, hh⟩ := strictHenselizationLocalStructure x
  let := hl
  let y := strictPoint x
  have hy : y default = IsLocalRing.closedPoint (Scheme.strictHenselizationRing x) := by
    have hlEval : IsLocalHom (Scheme.strictHenselizationRingPointEvaluation x) := by
      change IsLocalHom ((Scheme.strictHenselizationPointEvaluation x).comp
        (Scheme.smallStrictHenselizationColimitIso x).hom.hom)
      have hEval : IsLocalHom (Scheme.strictHenselizationPointEvaluation x) := by
        change IsLocalHom (CommRingCat.ofHom (Scheme.strictHenselizationPointEvaluation x)).hom
        rw [strictPointEvaluation_eq]
        infer_instance
      let := hEval
      let := isLocalHom_of_iso (Scheme.smallStrictHenselizationColimitIso x)
      exact RingHom.isLocalHom_comp _ _
    let := hlEval
    rw [Subsingleton.elim (default : Spec (.of Ω)) (IsLocalRing.closedPoint Ω)]
    exact IsLocalRing.comap_closedPoint (Scheme.strictHenselizationRingPointEvaluation x)
  refine (strictLocalSectionCone x).isIso_restriction y (strictPoint_comp_structuralMap x) ?_
    G ((Scheme.strictlyHenselianSections_geometricStalk_isIso hh y hy).1 _) _
    (Classical.choose_spec ((strictLocalSectionCone x).existsUnique_restriction G)).1
  intro i
  let n := (equivSmallModel.{u} (Scheme.strictHenselizationNeighbourhoods x)).inverse.obj i
  change y ≫ (strictLocalNeighbourhoodSection x i).left ≫
    pullback.fst ((Scheme.AffineEtale.Spec X).obj n.1).hom
      (Scheme.strictHenselizationStructuralMap x) = n.2.left
  dsimp only [n]
  simp only [strictLocalNeighbourhoodSection,
    MorphismProperty.Over.homMk, Over.homMk, CostructuredArrow.homMk, pullback.lift_fst]
  simpa only [Scheme.isoSpec_Spec_inv, Category.assoc] using
    Scheme.strictHenselizationRingPointEvaluation_pointed x i

@[reassoc]
private theorem strictMap_comp_structuralMap {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    localAcyclicityStrictMap f x ≫ Scheme.strictHenselizationStructuralMap (x ≫ f) =
      Scheme.strictHenselizationStructuralMap x ≫ f :=
  (Classical.choose_spec (existsUnique_localAcyclicityStrictMap f x)).1.1

@[reassoc]
private theorem strictPoint_comp_strictMap {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    strictPoint x ≫ localAcyclicityStrictMap f x = strictPoint (x ≫ f) :=
  (Classical.choose_spec (existsUnique_localAcyclicityStrictMap f x)).1.2

private noncomputable abbrev strictHenselizationCongr {S : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] {s t : Spec (.of Ω) ⟶ S} (h : s = t) :
    Scheme.strictHenselizationScheme s ≅ Scheme.strictHenselizationScheme t :=
  eqToIso (congrArg Scheme.strictHenselizationScheme h)

@[reassoc]
private theorem strictHenselizationCongr_comp_structuralMap {S : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] {s t : Spec (.of Ω) ⟶ S} (h : s = t) :
    (strictHenselizationCongr h).inv ≫ Scheme.strictHenselizationStructuralMap s =
      Scheme.strictHenselizationStructuralMap t := by
  subst t
  simp

@[reassoc]
private theorem strictPoint_comp_strictHenselizationCongr {S : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] {s t : Spec (.of Ω) ⟶ S} (h : s = t) :
    strictPoint t ≫ (strictHenselizationCongr h).inv = strictPoint s := by
  subst t
  simp

private theorem strictMap_comp {V X S : Scheme.{u}} (j : V ⟶ X) (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ V) :
    localAcyclicityStrictMap (j ≫ f) x ≫
        (strictHenselizationCongr (Category.assoc x j f).symm).hom =
      localAcyclicityStrictMap j x ≫ localAcyclicityStrictMap f (x ≫ j) := by
  let b := strictHenselizationCongr (Category.assoc x j f).symm
  change localAcyclicityStrictMap (j ≫ f) x ≫ b.hom =
    localAcyclicityStrictMap j x ≫ localAcyclicityStrictMap f (x ≫ j)
  apply (cancel_mono b.inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply (existsUnique_localAcyclicityStrictMap (j ≫ f) x).unique
  · exact (Classical.choose_spec (existsUnique_localAcyclicityStrictMap (j ≫ f) x)).1
  · constructor
    · change ((_ ≫ _) ≫ (strictHenselizationCongr _).inv) ≫
        Scheme.strictHenselizationStructuralMap (x ≫ j ≫ f) = _
      simp only [Category.assoc, strictHenselizationCongr_comp_structuralMap,
        strictMap_comp_structuralMap, strictMap_comp_structuralMap_assoc]
    · change strictPoint x ≫ (_ ≫ b.inv) = strictPoint (x ≫ j ≫ f)
      simp only [b, Category.assoc, strictPoint_comp_strictMap_assoc,
        strictPoint_comp_strictHenselizationCongr]

/-- The cohomology conditions on a fiber projection with coefficients on the strict source. -/
private def FiberCohomologyTest {Z T : Scheme.{u}} (p : Z ⟶ T)
    (F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}) : Prop :=
  Function.Bijective (cohomologyMap p F 0) ∧
    ∀ q : ℕ, 0 < q → Subsingleton (Sheaf.H ((upperStar AddCommGrpCat.{u + 1} p).obj F) q)

private theorem localAcyclicityTest_iff {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    {Ω' : Type u} [Field Ω'] [IsAlgClosed Ω']
    (t : Spec (.of Ω') ⟶ Scheme.strictHenselizationScheme (x ≫ f))
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (IsIso (localAcyclicityAlpha f x t G) ∧ ∀ q : ℕ, 0 < q → IsZero
      ((cohomology AddCommGrpCat.{u + 1} (localAcyclicityFiber f x t) (q : ℤ)).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((upperStar AddCommGrpCat.{u + 1}
            (pullback.fst (localAcyclicityStrictMap f x) t ≫
              Scheme.strictHenselizationStructuralMap x)).obj G)))) ↔
    FiberCohomologyTest (pullback.fst (localAcyclicityStrictMap f x) t)
      ((upperStar AddCommGrpCat.{u + 1} (Scheme.strictHenselizationStructuralMap x)).obj G) := by
  let Z := localAcyclicityFiber f x t
  let a := Scheme.strictHenselizationStructuralMap x
  let p : Z ⟶ Scheme.strictHenselizationScheme x := pullback.fst (localAcyclicityStrictMap f x) t
  let F := (upperStar AddCommGrpCat.{u + 1} a).obj G
  let e := (upperStarComp AddCommGrpCat.{u + 1} p a).app G
  refine and_congr ?_ (forall_congr' fun q ↦ forall_congr' fun _ ↦ ?_)
  · let r := Classical.choose ((strictLocalSectionCone x).existsUnique_restriction G)
    let c := (Sheaf.Γ Z.smallEtaleTopology AddCommGrpCat.{u + 1}).map e.inv
    let : IsIso r := isIso_strictLocalRestriction x G
    let : IsIso c := inferInstanceAs (IsIso
      ((Sheaf.Γ Z.smallEtaleTopology AddCommGrpCat.{u + 1}).map e.inv))
    change IsIso (r ≫ globalSectionsUpperStarMap AddCommGrpCat.{u + 1} p F ≫ c) ↔
      Function.Bijective (cohomologyMap p F 0)
    exact (isIso_comp_left_iff _ _).trans
      ((isIso_comp_right_iff _ _).trans (bijective_cohomologyMap_zero_iff p F).symm)
  · obtain ⟨eH⟩ := Scheme.nonempty_sheafH_extDerivedIso Z q
    let D := DerivedCategory.singleFunctor (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) 0 ⋙
      cohomology AddCommGrpCat.{u + 1} Z (q : ℤ)
    let comparison := eH.app ((upperStar AddCommGrpCat.{u + 1} p).obj F) ≪≫ (D.mapIso e).symm
    exact ⟨fun h ↦ AddCommGrpCat.isZero_iff_subsingleton.1 (h.of_iso comparison),
      fun h ↦ (AddCommGrpCat.isZero_iff_subsingleton.2 h).of_iso comparison.symm⟩

private theorem isLocallyAcyclicAtRelative_iff {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    IsLocallyAcyclicAtRelative f x G ↔
      ∀ (Ω' : Type u) [Field Ω'] [IsAlgClosed Ω']
        (t : Spec (.of Ω') ⟶ Scheme.strictHenselizationScheme (x ≫ f)),
        FiberCohomologyTest (pullback.fst (localAcyclicityStrictMap f x) t)
          ((upperStar AddCommGrpCat.{u + 1} (Scheme.strictHenselizationStructuralMap x)).obj G) := by
  constructor
  · intro h Ω' _ _ t
    exact (localAcyclicityTest_iff f x t G).1 (h Ω' t)
  · intro h Ω' _ _ t
    exact (localAcyclicityTest_iff f x t G).2 (h Ω' t)

private theorem fiberCohomologyTest_iff_of_square
    {Z₁ Z₂ T₁ T₂ : Scheme.{u}} (p₁ : Z₁ ⟶ T₁) (p₂ : Z₂ ⟶ T₂)
    (k : T₁ ⟶ T₂) (l : Z₁ ⟶ Z₂) [IsIso k] [IsIso l] (h : p₁ ≫ k = l ≫ p₂)
    {F₁ : Sheaf T₁.smallEtaleTopology AddCommGrpCat.{u + 1}}
    {F₂ : Sheaf T₂.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (e : F₁ ≅ (upperStar AddCommGrpCat.{u + 1} k).obj F₂) :
    FiberCohomologyTest p₁ F₁ ↔ FiberCohomologyTest p₂ F₂ := by
  refine and_congr ?_ (forall_congr' fun q ↦ forall_congr' fun _ ↦ ?_)
  · calc
      Function.Bijective (cohomologyMap p₁ F₁ 0) ↔
          Function.Bijective (cohomologyMap p₁ _ 0) :=
        bijective_cohomologyMap_iff_of_iso p₁ e 0
      _ ↔ Function.Bijective (cohomologyMap p₁ _ 0 ∘ cohomologyMap k F₂ 0) :=
        ((cohomologyMap_bijective k F₂ 0).of_comp_iff _).symm
      _ ↔ Function.Bijective (cohomologyMap (p₁ ≫ k) F₂ 0) :=
        bijective_cohomologyMap_comp_iff p₁ k _ rfl F₂ 0
      _ ↔ Function.Bijective (cohomologyMap l _ 0 ∘ cohomologyMap p₂ F₂ 0) :=
        (bijective_cohomologyMap_comp_iff l p₂ _ h.symm F₂ 0).symm
      _ ↔ Function.Bijective (cohomologyMap p₂ F₂ 0) :=
        (cohomologyMap_bijective l _ 0).of_comp_iff' _
  · let eFiber := (upperStar AddCommGrpCat.{u + 1} p₁).mapIso e ≪≫
      (upperStarComp AddCommGrpCat.{u + 1} p₁ k).symm.app F₂ ≪≫
      (upperStarComp AddCommGrpCat.{u + 1} l p₂ (p₁ ≫ k) h).app F₂
    let eqFiber := Equiv.ofBijective _ (Sheaf.H.map_bijective_of_iso eFiber q)
    let eqPullback := (cohomologyEquiv l ((upperStar AddCommGrpCat.{u + 1} p₂).obj F₂) q).toEquiv
    exact (eqFiber.trans eqPullback.symm).subsingleton_congr

/-- Relative local acyclicity at a geometric point is invariant under restricting
the source to an open subscheme containing that point. -/
theorem locallyAcyclicSourceOpenImmersion : LocallyAcyclicSourceOpenImmersionStatement.{u} := by
  intro V X S j _ f Ω _ _ x G
  let k := localAcyclicityStrictMap j x
  let : IsIso k := isIso_strictMap_openImmersion j x
  let b := strictHenselizationCongr (Category.assoc x j f).symm
  let a₁ := localAcyclicityStrictMap (j ≫ f) x
  let a₂ := localAcyclicityStrictMap f (x ≫ j)
  let s₁ := Scheme.strictHenselizationStructuralMap x
  let s₂ := Scheme.strictHenselizationStructuralMap (x ≫ j)
  let G₁ := (upperStar AddCommGrpCat.{u + 1} j).obj G
  let F₁ := (upperStar AddCommGrpCat.{u + 1} s₁).obj G₁
  let F₂ := (upperStar AddCommGrpCat.{u + 1} s₂).obj G
  have e : F₁ ≅ (upperStar AddCommGrpCat.{u + 1} k).obj F₂ :=
    (upperStarComp AddCommGrpCat.{u + 1} s₁ j).symm.app G ≪≫
      (upperStarComp AddCommGrpCat.{u + 1} k s₂ (s₁ ≫ j)
        (strictMap_comp_structuralMap j x).symm).app G
  have compare {Ω' : Type u} [Field Ω'] [IsAlgClosed Ω']
      (t₁ : Spec (.of Ω') ⟶ Scheme.strictHenselizationScheme (x ≫ j ≫ f))
      (t₂ : Spec (.of Ω') ⟶ Scheme.strictHenselizationScheme ((x ≫ j) ≫ f))
      (ht : t₁ ≫ b.hom = t₂) :
      FiberCohomologyTest (pullback.fst a₁ t₁) F₁ ↔
        FiberCohomologyTest (pullback.fst a₂ t₂) F₂ := by
    have ha : a₁ ≫ b.hom = k ≫ a₂ := strictMap_comp j f x
    have ht' : t₁ ≫ b.hom = 𝟙 _ ≫ t₂ := ht.trans (Category.id_comp t₂).symm
    let l := pullback.map a₁ t₁ a₂ t₂ k (𝟙 _) b.hom ha ht'
    let : IsIso l := pullback.map_isIso a₁ t₁ a₂ t₂ k (𝟙 _) b.hom ha ht'
    exact fiberCohomologyTest_iff_of_square _ _ k l (pullback.lift_fst _ _ _).symm e
  refine (isLocallyAcyclicAtRelative_iff (j ≫ f) x G₁).trans
    (Iff.trans ?_ (isLocallyAcyclicAtRelative_iff f (x ≫ j) G).symm)
  constructor
  · intro h Ω' _ _ t
    have ht : (t ≫ b.inv) ≫ b.hom = t := by
      calc
        (t ≫ b.inv) ≫ b.hom = t ≫ (b.inv ≫ b.hom) := Category.assoc _ _ _
        _ = t ≫ 𝟙 _ := congrArg (fun m ↦ t ≫ m) b.inv_hom_id
        _ = t := Category.comp_id t
    exact (compare (t ≫ b.inv) t ht).1 (h Ω' (t ≫ b.inv))
  · intro h Ω' _ _ t
    exact (compare t (t ≫ b.hom) rfl).2 (h Ω' (t ≫ b.hom))

end Langlands.AlgebraicGeometry
