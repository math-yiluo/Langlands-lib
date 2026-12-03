import Langlands.CategoryTheory.DerivedUnitConeRestriction
import Langlands.CategoryTheory.DerivedExactOnComplexes
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.BaseChangeMateIsIso
import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareIsoSymm

/-!
# Computing comparisons of exact functors on complexes
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Langlands.DerivedCone

open DerivedCategory CategoryTheory.Functor

section Square

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [Abelian A] [Abelian B] [Abelian A'] [Abelian B']
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory A'] [HasDerivedCategory B']
  {F : A ⥤ B} {F' : A' ⥤ B'} {t : A ⥤ A'} {s : B ⥤ B'}
  [F.Additive] [F'.Additive] [t.Additive] [s.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [PreservesFiniteLimits t] [PreservesFiniteColimits t]
  [PreservesFiniteLimits s] [PreservesFiniteColimits s]
  {LF : DerivedCategory A ⥤ DerivedCategory B} {LF' : DerivedCategory A' ⥤ DerivedCategory B'}
  (e : F ⋙ s ≅ t ⋙ F') (p : LF ≅ F.mapDerivedCategory) (q : LF' ≅ F'.mapDerivedCategory)

/-- The comparison of exact functors transported to alternate realizations of `F` and `F'`
on the derived categories. -/
def exactSquareTransport : LF ⋙ s.mapDerivedCategory ≅ t.mapDerivedCategory ⋙ LF' :=
  isoWhiskerRight p s.mapDerivedCategory ≪≫ mapDerivedCategorySquareIso e ≪≫
    isoWhiskerLeft t.mapDerivedCategory q.symm

/-- A square of exact functors is computed by the pointwise square on complexes even after
transport of both horizontal functors to other realizations of those functors. -/
theorem fstRealization_exactSquareTransport
    (α : Qh ⋙ LF ≅ F.mapHomotopyCategory (.up ℤ) ⋙ Qh)
    (α' : Qh ⋙ LF' ≅ F'.mapHomotopyCategory (.up ℤ) ⋙ Qh)
    (hp : whiskerLeft Qh p.hom ≫ F.mapDerivedCategoryFactorsh.hom = α.hom)
    (hq : whiskerLeft Qh q.hom ≫ F'.mapDerivedCategoryFactorsh.hom = α'.hom) :
    FstRealization e.hom α α' t.mapDerivedCategoryFactors s.mapDerivedCategoryFactors
      (exactSquareTransport e p q).hom := by
  intro K
  have hn : LF'.map (t.mapDerivedCategoryFactors.hom.app K) ≫
        q.hom.app (Q.obj ((t.mapHomologicalComplex (.up ℤ)).obj K)) =
      q.hom.app (t.mapDerivedCategory.obj (Q.obj K)) ≫
        F'.mapDerivedCategory.map (t.mapDerivedCategoryFactors.hom.app K) :=
    q.hom.naturality (t.mapDerivedCategoryFactors.hom.app K)
  have he := mapDerivedCategorySquareIso_hom_app_Q_obj e K
  rw [mapHomologicalComplexCompIso_comp_inv_app] at he
  simp only [exactSquareTransport, Iso.trans_hom, NatTrans.comp_app, isoWhiskerRight_hom,
    isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app, Iso.symm_hom,
    objQIso_hom_eq F p α hp, objQIso_hom_eq F' q α' hq, Category.assoc,
    CategoryTheory.Functor.map_comp]
  simp only [mapDerivedCategorySquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc] at he
  rw [reassoc_of% hn, Iso.inv_hom_id_app_assoc, he]

end Square

end Langlands.DerivedCone
