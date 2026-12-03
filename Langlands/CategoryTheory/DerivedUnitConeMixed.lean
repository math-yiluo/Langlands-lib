import Langlands.CategoryTheory.DerivedConeExchangePasting
import Langlands.CategoryTheory.UnitExchangePasting
import WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Mixed pasting for derived exchanges of unit cones
-/

noncomputable section

universe w w'

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.Functor Pretriangulated

namespace Langlands.DerivedCone

section CochainFactors

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  {F : A ⥤ B} {G : B ⥤ C} [F.Additive] [G.Additive]
  {LF : DerivedCategory A ⥤ DerivedCategory B} {LG : DerivedCategory B ⥤ DerivedCategory C}
  (γF : DerivedCategory.Q ⋙ LF ≅ F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (γG : DerivedCategory.Q ⋙ LG ≅ G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)

/-- The factorization on cochain complexes of a composite of two functors on derived categories. -/
abbrev compositeCochainFactors :
    DerivedCategory.Q ⋙ (LF ⋙ LG) ≅ (F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  (CategoryTheory.Functor.associator _ _ _).symm ≪≫ isoWhiskerRight γF LG ≪≫ (CategoryTheory.Functor.associator _ _ _) ≪≫
    isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) γG ≪≫
    (CategoryTheory.Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)) DerivedCategory.Q

@[simp]
theorem compositeCochainFactors_hom_app (K : CochainComplex A ℤ) :
    (compositeCochainFactors γF γG).hom.app K =
      LG.map (γF.hom.app K) ≫ γG.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  have h : (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app K = 𝟙 _ := by
    ext n
    simp only [mapHomologicalComplexCompIso_hom_app_f, Iso.refl_hom, NatTrans.id_app,
      HomologicalComplex.id_f]
    rfl
  simp [compositeCochainFactors, h]

end CochainFactors

section Mixed

variable {A S G A' S' G' : Type*} [Category* A] [Category* S] [Category* G] [Category* A'] [Category* S']
  [Category* G'] [Abelian A] [Abelian S] [Abelian G] [Abelian A'] [Abelian S'] [Abelian G']
  [HasDerivedCategory A] [HasDerivedCategory S] [HasDerivedCategory A'] [HasDerivedCategory S']
  [IsGrothendieckAbelian.{w} A] [IsGrothendieckAbelian.{w'} A']
  {i : A ⥤ S} {j : A ⥤ G} {r : G ⥤ A} [i.Additive] [j.Additive] [r.Additive] (adj : j ⊣ r)
  {i' : A' ⥤ S'} {j' : A' ⥤ G'} {r' : G' ⥤ A'} [i'.Additive] [j'.Additive] [r'.Additive]
  (adj' : j' ⊣ r')
  (t : A ⥤ A) (s : S ⥤ S) (g : G ⥤ G) [t.Additive] [s.Additive]
  (t' : A' ⥤ A') (s' : S' ⥤ S') (g' : G' ⥤ G') [t'.Additive] [s'.Additive]
  (rt : A' ⥤ A) (rs : S' ⥤ S) (rg : G' ⥤ G) [rt.Additive] [rs.Additive]
  (a : i ⋙ s ≅ t ⋙ i) (a' : i' ⋙ s' ≅ t' ⋙ i') (ar : i' ⋙ rs ≅ rt ⋙ i)
  (c : t ⋙ j ≅ j ⋙ g) (c' : t' ⋙ j' ≅ j' ⋙ g') (cr : rt ⋙ j ≅ j' ⋙ rg)
  (ut : t' ⋙ rt ≅ rt ⋙ t) (us : s' ⋙ rs ≅ rs ⋙ s) (ug : g' ⋙ rg ≅ rg ⋙ g)
  {Lt : DerivedCategory A ⥤ DerivedCategory A} {Ls : DerivedCategory S ⥤ DerivedCategory S}
  [Ls.CommShift ℤ]
  {Lt' : DerivedCategory A' ⥤ DerivedCategory A'} {Ls' : DerivedCategory S' ⥤ DerivedCategory S'}
  [Ls'.CommShift ℤ]
  {LRt : DerivedCategory A' ⥤ DerivedCategory A} {LRs : DerivedCategory S' ⥤ DerivedCategory S}
  [LRs.CommShift ℤ]
  (γt : DerivedCategory.Q ⋙ Lt ≅ t.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (γs : DerivedCategory.Q ⋙ Ls ≅ s.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (γt' : DerivedCategory.Q ⋙ Lt' ≅ t'.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (γs' : DerivedCategory.Q ⋙ Ls' ≅ s'.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (γrt : DerivedCategory.Q ⋙ LRt ≅ rt.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  (γrs : DerivedCategory.Q ⋙ LRs ≅ rs.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
  [NatTrans.CommShift γs.hom ℤ] [NatTrans.CommShift γs'.hom ℤ] [NatTrans.CommShift γrs.hom ℤ]
  (LT : Lt' ⋙ LRt ⟶ LRt ⋙ Lt) (LS : Ls' ⋙ LRs ⟶ LRs ⋙ Ls)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- The mixed square on third vertices is obtained by pasting through a common exchange of
unit cones. The two orders at the module level must agree on the special pullbacks and on
the generic pullbacks. The comparisons `LT` and `LS` must lift the commutations `ut` and `us`
on cochain complexes. -/
theorem derivedUnitCone_mixed_hom₃
    (hi : ∀ M, rs.map (a'.hom.app M) ≫ ar.hom.app (t'.obj M) ≫ i.map (ut.hom.app M) =
      us.hom.app (i'.obj M) ≫ s.map (ar.hom.app M) ≫ a.hom.app (rt.obj M))
    (hj : ∀ M, cr.hom.app (t'.obj M) ≫ rg.map (c'.hom.app M) ≫ ug.hom.app (j'.obj M) =
      j.map (ut.hom.app M) ≫ c.hom.app (rt.obj M) ≫ g.map (cr.hom.app M))
    (hT : ∀ K : CochainComplex A' ℤ, LT.app (DerivedCategory.Q.obj K) ≫
        Lt.map (γrt.hom.app K) ≫ γt.hom.app ((rt.mapHomologicalComplex (.up ℤ)).obj K) =
      LRt.map (γt'.hom.app K) ≫ γrt.hom.app ((t'.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex ut.hom (.up ℤ)).app K))
    (hS : ∀ K : CochainComplex S' ℤ, LS.app (DerivedCategory.Q.obj K) ≫
        Ls.map (γrs.hom.app K) ≫ γs.hom.app ((rs.mapHomologicalComplex (.up ℤ)).obj K) =
      LRs.map (γs'.hom.app K) ≫ γrs.hom.app ((s'.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex us.hom (.up ℤ)).app K))
    (E : derivedConeTriangle (whiskeredUnit i adj) ⋙ Ls.mapTriangle ⟶
      Lt ⋙ derivedConeTriangle (whiskeredUnit i adj))
    (E' : derivedConeTriangle (whiskeredUnit i' adj') ⋙ Ls'.mapTriangle ⟶
      Lt' ⋙ derivedConeTriangle (whiskeredUnit i' adj'))
    (Er : derivedConeTriangle (whiskeredUnit i' adj') ⋙ LRs.mapTriangle ⟶
      LRt ⋙ derivedConeTriangle (whiskeredUnit i adj))
    (he : derivedConeTriangleExchangeWithUnit (whiskeredUnit i adj) (whiskeredUnit i adj)
      t s a.hom (unitExchangeSnd adj adj a.hom c) (unitExchange_comm _ _ _ _) γt γs = E)
    (he' : derivedConeTriangleExchangeWithUnit (whiskeredUnit i' adj') (whiskeredUnit i' adj')
      t' s' a'.hom (unitExchangeSnd adj' adj' a'.hom c') (unitExchange_comm _ _ _ _) γt' γs' = E')
    (her : derivedConeTriangleExchangeWithUnit (whiskeredUnit i' adj') (whiskeredUnit i adj)
      rt rs ar.hom (unitExchangeSnd adj' adj ar.hom cr) (unitExchange_comm _ _ _ _) γrt γrs = Er)
    (X : DerivedCategory A') :
    LRs.map (E'.app X).hom₃ ≫ (Er.app (Lt'.obj X)).hom₃ ≫
      ((derivedConeTriangle (whiskeredUnit i adj)).map (LT.app X)).hom₃ =
    LS.app ((derivedConeTriangle (whiskeredUnit i' adj')).obj X).obj₃ ≫
      Ls.map (Er.app X).hom₃ ≫ (E.app (LRt.obj X)).hom₃ := by
  subst E E' Er
  let a₃ : i' ⋙ (s' ⋙ rs) ≅ (t' ⋙ rt) ⋙ i := isoWhiskerRight a' rs ≪≫ isoWhiskerLeft t' ar
  let c₃ : (t' ⋙ rt) ⋙ j ≅ j' ⋙ (g' ⋙ rg) := isoWhiskerLeft t' cr ≪≫ isoWhiskerRight c' rg
  let γT := compositeCochainFactors γt' γrt
  let γS := compositeCochainFactors γs' γrs
  have : NatTrans.CommShift γS.hom ℤ := by
    dsimp only [γS, compositeCochainFactors, Iso.trans_hom, Iso.symm_hom,
      isoWhiskerRight_hom, isoWhiskerLeft_hom]
    infer_instance
  have ha₀ (M : A') : a₃.hom.app M ≫ i.map (NatTrans.app (𝟙 (t' ⋙ rt)) M) =
      NatTrans.app (𝟙 (s' ⋙ rs)) (i'.obj M) ≫ rs.map (a'.hom.app M) ≫ ar.hom.app (t'.obj M) := by
    simp [a₃]
  have hc₀ (M : A') : c₃.hom.app M ≫ NatTrans.app (𝟙 (g' ⋙ rg)) (j'.obj M) =
      j.map (NatTrans.app (𝟙 (t' ⋙ rt)) M) ≫ cr.hom.app (t'.obj M) ≫ rg.map (c'.hom.app M) := by
    simp [c₃]
  have hb₀ := unitExchangeSnd_paste_along adj' adj' adj ar.hom a'.hom a₃.hom cr c' c₃
    (𝟙 _) (𝟙 _) (𝟙 _) ha₀ hc₀
  have h₀ := derivedConeTriangleExchangeWithUnit_comp_hom₃
    (whiskeredUnit i' adj') (whiskeredUnit i' adj') (whiskeredUnit i adj)
    t' s' a'.hom (unitExchangeSnd adj' adj' a'.hom c') (unitExchange_comm _ _ _ _)
    rt rs ar.hom (unitExchangeSnd adj' adj ar.hom cr) (unitExchange_comm _ _ _ _)
    (t' ⋙ rt) (s' ⋙ rs) a₃.hom (unitExchangeSnd adj' adj a₃.hom c₃) (unitExchange_comm _ _ _ _)
    (𝟙 _) (𝟙 _) γt' γs' γrt γrs γT γS (𝟙 _) (𝟙 _)
    ha₀ hb₀ (by
      intro K
      simp only [γT, compositeCochainFactors_hom_app, NatTrans.id_app,
        NatTrans.mapHomologicalComplex_id, CategoryTheory.Functor.map_id, Category.id_comp]
      exact (Category.comp_id _).symm)
    (by
      intro K
      simp only [γS, compositeCochainFactors_hom_app, NatTrans.id_app,
        NatTrans.mapHomologicalComplex_id, CategoryTheory.Functor.map_id, Category.id_comp]
      exact (Category.comp_id _).symm) X
  simp only [NatTrans.id_app, CategoryTheory.Functor.map_id, id_hom₃, Category.id_comp] at h₀
  have h₀' := (Category.comp_id _).symm.trans h₀
  have ha₁ (M : A') : a₃.hom.app M ≫ i.map (ut.hom.app M) =
      us.hom.app (i'.obj M) ≫ s.map (ar.hom.app M) ≫ a.hom.app (rt.obj M) := by
    simpa [a₃, Category.assoc] using hi M
  have hc₁ (M : A') : c₃.hom.app M ≫ ug.hom.app (j'.obj M) =
      j.map (ut.hom.app M) ≫ c.hom.app (rt.obj M) ≫ g.map (cr.hom.app M) := by
    simpa [c₃, Category.assoc] using hj M
  have hb₁ := unitExchangeSnd_paste_along adj' adj adj a.hom ar.hom a₃.hom c cr c₃
    ut.hom us.hom ug.hom ha₁ hc₁
  have h₁ := derivedConeTriangleExchangeWithUnit_comp_hom₃
    (whiskeredUnit i' adj') (whiskeredUnit i adj) (whiskeredUnit i adj)
    rt rs ar.hom (unitExchangeSnd adj' adj ar.hom cr) (unitExchange_comm _ _ _ _)
    t s a.hom (unitExchangeSnd adj adj a.hom c) (unitExchange_comm _ _ _ _)
    (t' ⋙ rt) (s' ⋙ rs) a₃.hom (unitExchangeSnd adj' adj a₃.hom c₃) (unitExchange_comm _ _ _ _)
    ut.hom us.hom γrt γrs γt γs γT γS LT LS ha₁ hb₁
    (by intro K; simpa only [γT, compositeCochainFactors_hom_app, Category.assoc] using hT K)
    (by intro K; simpa only [γS, compositeCochainFactors_hom_app, Category.assoc] using hS K) X
  rw [h₀', Category.assoc] at h₁
  exact h₁

end Mixed

end Langlands.DerivedCone
