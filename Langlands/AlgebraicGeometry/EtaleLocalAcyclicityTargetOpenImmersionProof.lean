import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport
import WeilConjectures.AlgebraicGeometry.Sites.StrictLocalizationOpenImmersion
import WeilConjectures.AlgebraicGeometry.Strict.Henselization.StrictHenselizationClosedFiberComparison
import WeilConjectures.SixFunctors.BaseChange.GlobalSections

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.AlgebraicGeometry

open Etale

/-- The two evaluations of the strict henselization agree on each pointed affine
étale neighbourhood. -/
private theorem strictHenselizationPointEvaluation_eq_eval
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) :
    CommRingCat.ofHom (Scheme.strictHenselizationPointEvaluation s) =
      Scheme.strictHenselizationEval s := by
  let hc := Scheme.isColimitSmallStrictHenselizationCocone s
  apply hc.hom_ext
  intro i
  change (Scheme.smallStrictHenselizationCocone s).ι.app i ≫
    hc.desc (Scheme.strictHenselizationPointCocone s) = _
  rw [hc.fac]
  let U := (Scheme.strictHenselizationAffineInclusion s).obj
    ((equivSmallModel.{u} (Scheme.strictHenselizationNeighbourhoods s)).inverse.obj i.unop)
  exact (Scheme.ι_strictHenselizationEval s U).symm

/-- The canonical pointed map in local acyclicity is invertible along an open immersion. -/
private theorem strictMap_isIso_of_isOpenImmersion
    {V S : Scheme.{u}} (j : V ⟶ S) [IsOpenImmersion j]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ V) :
    IsIso (localAcyclicityStrictMap j s) := by
  let comparison {T : Scheme.{u}} (y : Spec (.of Ω) ⟶ T) :
      Scheme.strictHenselizationScheme y ≅ Scheme.strictLocalization y :=
    Scheme.Spec.mapIso (Scheme.smallStrictHenselizationColimitIso y).symm.op
  let point {T : Scheme.{u}} (y : Spec (.of Ω) ⟶ T) :
      Spec (.of Ω) ⟶ Scheme.strictHenselizationScheme y :=
    Spec.map (CommRingCat.ofHom (Scheme.strictHenselizationRingPointEvaluation y))
  have hbase {T : Scheme.{u}} (y : Spec (.of Ω) ⟶ T) :
      (comparison y).hom ≫ Scheme.strictLocalizationToBase y =
        Scheme.strictHenselizationStructuralMap y :=
    Scheme.smallStrictHenselizationColimitIso_toBase y
  have hpoint {T : Scheme.{u}} (y : Spec (.of Ω) ⟶ T) :
      point y ≫ (comparison y).hom = Spec.map (Scheme.strictHenselizationEval y) := by
    apply (comparison y).eq_comp_inv.mp
    exact (Scheme.Spec_map_strictHenselizationRingPointEvaluation y).trans
      (congrArg (fun z ↦ Spec.map z ≫ Spec.map (Scheme.smallStrictHenselizationColimitIso y).hom)
        (strictHenselizationPointEvaluation_eq_eval y))
  have := Scheme.isIso_strictLocalizationMap_of_isOpenImmersion j s
  let k := (comparison s).hom ≫ Scheme.strictLocalizationMap j s ≫ (comparison (s ≫ j)).inv
  have hk : k = localAcyclicityStrictMap j s := by
    refine (existsUnique_localAcyclicityStrictMap j s).unique ⟨?_, ?_⟩
      (existsUnique_localAcyclicityStrictMap j s).choose_spec.1
    · dsimp only [k]
      rw [Category.assoc, Category.assoc, ← hbase (s ≫ j), Iso.inv_hom_id_assoc,
        Scheme.strictLocalizationMap_comp_strictLocalizationToBase, ← Category.assoc, hbase s]
    · change point s ≫ k = point (s ≫ j)
      calc
        point s ≫ k =
            Spec.map (Scheme.strictHenselizationEval s) ≫
              Scheme.strictLocalizationMap j s ≫ (comparison (s ≫ j)).inv :=
          (reassoc_of% (hpoint s)) _
        _ = point (s ≫ j) := by
          rw [← Category.assoc, Scheme.spec_map_strictHenselizationEval_comp_strictLocalizationMap,
            ← hpoint (s ≫ j), Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← hk]
  dsimp only [k]
  infer_instance

/-- The strict henselizations at compatible geometric points of an open immersion
are isomorphic over the open immersion and with their distinguished geometric points. -/
theorem exists_strictHenselizationIso_of_isOpenImmersion
    {V S : Scheme.{u}} (j : V ⟶ S) [IsOpenImmersion j]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ V)
    (s : Spec (.of Ω) ⟶ S) (hs : y ≫ j = s) :
    ∃ e : Scheme.strictHenselizationScheme y ≅ Scheme.strictHenselizationScheme s,
      e.hom ≫ Scheme.strictHenselizationStructuralMap s =
        Scheme.strictHenselizationStructuralMap y ≫ j ∧
      Spec.map (CommRingCat.ofHom (Scheme.strictHenselizationRingPointEvaluation y)) ≫ e.hom =
        Spec.map (CommRingCat.ofHom (Scheme.strictHenselizationRingPointEvaluation s)) := by
  subst s
  have := strictMap_isIso_of_isOpenImmersion j y
  exact ⟨asIso (localAcyclicityStrictMap j y),
    (existsUnique_localAcyclicityStrictMap j y).choose_spec.1⟩

/-- The inverse image composition isomorphism in the canonical map can be cancelled
when testing invertibility. -/
private theorem isIso_localAcyclicityAlpha_iff
    {X S : Scheme.{u}} (f : X ⟶ S) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ X) {Ω' : Type u} [Field Ω'] [IsAlgClosed Ω']
    (t : Spec (.of Ω') ⟶ Scheme.strictHenselizationScheme (x ≫ f))
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    IsIso (localAcyclicityAlpha f x t G) ↔
      IsIso (Classical.choose ((strictLocalSectionCone x).existsUnique_restriction G) ≫
        globalSectionsUpperStarMap AddCommGrpCat.{u + 1}
          (pullback.fst (localAcyclicityStrictMap f x) t)
          ((upperStar AddCommGrpCat.{u + 1} (Scheme.strictHenselizationStructuralMap x)).obj G)) := by
  let A := AddCommGrpCat.{u + 1}
  let p := pullback.fst (localAcyclicityStrictMap f x) t
  let m := Scheme.strictHenselizationStructuralMap x
  let e := (Sheaf.Γ (pullback (localAcyclicityStrictMap f x) t).smallEtaleTopology A).mapIso
    ((upperStarComp A p m).app G)
  let r := Classical.choose ((strictLocalSectionCone x).existsUnique_restriction G)
  let a := globalSectionsUpperStarMap A p ((upperStar A m).obj G)
  change IsIso (r ≫ a ≫ e.inv) ↔ IsIso (r ≫ a)
  rw [← Category.assoc]
  exact isIso_comp_right_iff _ e.inv

/-- Pullback of global sections along a map over the coefficient scheme commutes with an
isomorphism of its domain. Composing with an incoming map preserves this comparison. -/
private theorem isIso_comp_sectionsPullback_iff
    {X Y Z : Scheme.{u}} (e : Y ≅ Z) (p : Y ⟶ X) (p' : Z ⟶ X) (hp : p = e.hom ≫ p')
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    {M : AddCommGrpCat.{u + 1}}
    (r : M ⟶ (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj G) :
    IsIso (r ≫ globalSectionsUpperStarMap AddCommGrpCat.{u + 1} p G) ↔
      IsIso (r ≫ globalSectionsUpperStarMap AddCommGrpCat.{u + 1} p' G) := by
  let A := AddCommGrpCat.{u + 1}
  let a := globalSectionsUpperStarMap A p G
  let b := globalSectionsUpperStarMap A p' G
  let γ := ((Sheaf.Γ Y.smallEtaleTopology A).mapIso
    ((upperStarComp A e.hom p' p hp).app G)).hom
  let δ := (globalSectionsUpperStarIso A e.hom ((upperStar A p').obj G)).hom
  have hcomp : (r ≫ a) ≫ γ = (r ≫ b) ≫ δ := by
    exact (Category.assoc r a γ).trans ((congrArg (r ≫ ·)
      (globalSectionsUpperStarMap_comp' A e.hom p' p hp G)).trans (Category.assoc r b δ).symm)
  calc
    IsIso (r ≫ a) ↔ IsIso ((r ≫ a) ≫ γ) := (isIso_comp_right_iff _ γ).symm
    _ ↔ IsIso ((r ≫ b) ≫ δ) := hcomp ▸ Iff.rfl
    _ ↔ IsIso (r ≫ b) := isIso_comp_right_iff _ δ

/-- Étale sheaf cohomology after pullback from a common scheme agrees along an
isomorphism over that scheme. -/
private noncomputable def cohomologyIsoOfIsoOver
    {X Y Z : Scheme.{u}} (e : Y ≅ Z) (p : Y ⟶ X) (p' : Z ⟶ X) (hp : p = e.hom ≫ p')
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℤ) :
    (cohomology AddCommGrpCat.{u + 1} Y q).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((upperStar AddCommGrpCat.{u + 1} p).obj G)) ≅
      (cohomology AddCommGrpCat.{u + 1} Z q).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((upperStar AddCommGrpCat.{u + 1} p').obj G)) := by
  let A := AddCommGrpCat.{u + 1}
  let H := (upperStar A p').obj G
  let c : (upperStar A p).obj G ≅ (upperStar A e.hom).obj H :=
    (upperStarComp A e.hom p' p hp).app G
  let d := (DerivedCategory.singleFunctor _ 0).mapIso c ≪≫
    ((upperStar A e.hom).mapDerivedCategorySingleFunctor 0).symm.app H
  exact (cohomology A Y q).mapIso d ≪≫
    (DerivedCategory.homologyFunctor A q).mapIso
      ((upperStarCompRightDerivedGlobalSectionsIso A e).app
        ((DerivedCategory.singleFunctor _ 0).obj H))

private theorem localAcyclicity_of_strictTargetIso
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : X ⟶ T)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (e : Scheme.strictHenselizationScheme (x ≫ f) ≅ Scheme.strictHenselizationScheme (x ≫ g))
    (he : localAcyclicityStrictMap f x ≫ e.hom = localAcyclicityStrictMap g x) :
    IsLocallyAcyclicAtRelative g x G → IsLocallyAcyclicAtRelative f x G := by
  intro h Ω' _ _ t
  let t' := t ≫ e.hom
  let E : pullback (localAcyclicityStrictMap f x) t ≅ pullback (localAcyclicityStrictMap g x) t' := by
    let a := localAcyclicityStrictMap f x
    let b := localAcyclicityStrictMap g x
    have h₁ : a ≫ e.hom = 𝟙 _ ≫ b := he.trans (Category.id_comp _).symm
    have h₂ : t ≫ e.hom = 𝟙 _ ≫ t' := (Category.id_comp _).symm
    have := pullback.map_isIso a t b t' (𝟙 _) (𝟙 _) e.hom h₁ h₂
    exact asIso (pullback.map a t b t' (𝟙 _) (𝟙 _) e.hom h₁ h₂)
  let a := pullback.fst (localAcyclicityStrictMap f x) t
  let b := pullback.fst (localAcyclicityStrictMap g x) t'
  let m := Scheme.strictHenselizationStructuralMap x
  have hE : E.hom ≫ b = a := by
    simp only [E, a, b, asIso_hom, pullback.lift_fst, Category.comp_id]
  have hp : a ≫ m = E.hom ≫ b ≫ m :=
    (congrArg (· ≫ m) hE).symm.trans (Category.assoc _ _ _)
  obtain ⟨hα, hH⟩ := h Ω' t'
  constructor
  · apply (isIso_localAcyclicityAlpha_iff f x t G).mpr
    exact (isIso_comp_sectionsPullback_iff E a b hE.symm
      ((upperStar AddCommGrpCat.{u + 1} m).obj G) _).mpr
      ((isIso_localAcyclicityAlpha_iff g x t' G).mp hα)
  · intro q hq
    exact (hH q hq).of_iso (cohomologyIsoOfIsoOver E (a ≫ m) (b ≫ m) hp G (q : ℤ))

/-- Relative local acyclicity is invariant under a strict target isomorphism
that identifies the strict-local maps from the same source. -/
theorem localAcyclicity_iff_of_strictTargetIso
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : X ⟶ T)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (e : Scheme.strictHenselizationScheme (x ≫ f) ≅ Scheme.strictHenselizationScheme (x ≫ g))
    (he : localAcyclicityStrictMap f x ≫ e.hom = localAcyclicityStrictMap g x) :
    IsLocallyAcyclicAtRelative f x G ↔ IsLocallyAcyclicAtRelative g x G :=
  ⟨localAcyclicity_of_strictTargetIso g f x G e.symm (e.comp_inv_eq.mpr he.symm),
    localAcyclicity_of_strictTargetIso f g x G e he⟩

/-- Relative étale local acyclicity at a geometric point is local on the target
for open immersions. -/
theorem locallyAcyclicTargetOpenImmersion : LocallyAcyclicTargetOpenImmersionStatement.{u} := by
  intro X S' S f j _ Ω _ _ x G
  obtain ⟨e, hbase, hpoint⟩ := exists_strictHenselizationIso_of_isOpenImmersion j (x ≫ f)
    (x ≫ (f ≫ j)) (Category.assoc x f j)
  have hf := (existsUnique_localAcyclicityStrictMap f x).choose_spec.1
  have hfbase : localAcyclicityStrictMap f x ≫ Scheme.strictHenselizationStructuralMap (x ≫ f) =
      Scheme.strictHenselizationStructuralMap x ≫ f := hf.1
  let point {T : Scheme.{u}} (y : Spec (.of Ω) ⟶ T) :
      Spec (.of Ω) ⟶ Scheme.strictHenselizationScheme y :=
    Spec.map (CommRingCat.ofHom (Scheme.strictHenselizationRingPointEvaluation y))
  have hfpoint : point x ≫ localAcyclicityStrictMap f x = point (x ≫ f) := hf.2
  have he : localAcyclicityStrictMap f x ≫ e.hom = localAcyclicityStrictMap (f ≫ j) x := by
    refine (existsUnique_localAcyclicityStrictMap (f ≫ j) x).unique ⟨?_, ?_⟩
      (existsUnique_localAcyclicityStrictMap (f ≫ j) x).choose_spec.1
    · rw [Category.assoc, hbase, ← Category.assoc, hfbase, Category.assoc]
    · change point x ≫ (localAcyclicityStrictMap f x ≫ e.hom) = point (x ≫ (f ≫ j))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom) hfpoint).trans hpoint)
  exact (localAcyclicity_iff_of_strictTargetIso f (f ≫ j) x G e he).symm

end Langlands.AlgebraicGeometry
