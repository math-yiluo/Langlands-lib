import Langlands.CategoryTheory.DerivedConeTensorExchangeWithUnit
import Langlands.CategoryTheory.DerivedUnitConeTensorExchange

/-!
# Exchange of the tensor comparisons of derived cone triangles of units via computation units

For adjunctions `j ⊣ r`, `j' ⊣ r'` and functors `i`, `i'`, the derived cone triangles of the
whiskered units `i ⟶ (j ⋙ r) ⋙ i` and `i' ⟶ (j' ⋙ r') ⋙ i'` carry the tensor comparisons
`unitConeTensorHom`. Along a square of functors `t`, `s`, `g` with comparisons
`a : i ⋙ s ⟶ t ⋙ i'` and `c : t ⋙ j' ≅ j ⋙ g`, the cone triangles are exchanged by
`DerivedCone.derivedConeTriangleExchangeWithUnit` with second comparison
`DerivedCone.unitExchangeSnd`. `unitConeTensorHom_exchangeWithUnit_hom₃` proves that this exchange
is compatible with the tensor comparisons on third vertices. Unlike
`unitConeTensorHom_exchange_hom₃`, it assumes neither that `t` preserves K-injective complexes nor
that it preserves K-flat complexes.
-/

noncomputable section

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory Limits MonoidalCategory DerivedCategory

namespace Langlands.DerivedTensorCone

open DerivedCone

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] [IsGrothendieckAbelian.{v₁} 𝒜]
  [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜] [MonoidalClosed 𝒜] [BraidedCategory 𝒜]
  {𝒢 : Type u₂} [Category.{v₂} 𝒢] [Abelian 𝒢] [IsGrothendieckAbelian.{v₂} 𝒢]
  [MonoidalCategory 𝒢] [MonoidalPreadditive 𝒢] [MonoidalClosed 𝒢] [BraidedCategory 𝒢]
  {𝒮 : Type u₃} [Category.{v₃} 𝒮] [Abelian 𝒮] [IsGrothendieckAbelian.{v₃} 𝒮]
  [MonoidalCategory 𝒮] [MonoidalPreadditive 𝒮] [MonoidalClosed 𝒮] [BraidedCategory 𝒮]
  {𝒜' : Type u₄} [Category.{v₄} 𝒜'] [Abelian 𝒜'] [IsGrothendieckAbelian.{v₄} 𝒜']
  [MonoidalCategory 𝒜'] [MonoidalPreadditive 𝒜'] [MonoidalClosed 𝒜'] [BraidedCategory 𝒜']
  {𝒢' : Type u₅} [Category.{v₅} 𝒢'] [Abelian 𝒢'] [IsGrothendieckAbelian.{v₅} 𝒢']
  [MonoidalCategory 𝒢'] [MonoidalPreadditive 𝒢'] [MonoidalClosed 𝒢'] [BraidedCategory 𝒢']
  {𝒮' : Type u₆} [Category.{v₆} 𝒮'] [Abelian 𝒮'] [IsGrothendieckAbelian.{v₆} 𝒮']
  [MonoidalCategory 𝒮'] [MonoidalPreadditive 𝒮'] [MonoidalClosed 𝒮'] [BraidedCategory 𝒮']

local instance hasColimitsOfSize_unitConeTensorExchangeWithUnit_𝒜 :
    HasColimitsOfSize.{0, 0} 𝒜 :=
  hasColimitsOfSizeShrink 𝒜

local instance hasColimitsOfSize_unitConeTensorExchangeWithUnit_𝒢 :
    HasColimitsOfSize.{0, 0} 𝒢 :=
  hasColimitsOfSizeShrink 𝒢

local instance hasColimitsOfSize_unitConeTensorExchangeWithUnit_𝒮 :
    HasColimitsOfSize.{0, 0} 𝒮 :=
  hasColimitsOfSizeShrink 𝒮

local instance hasColimitsOfSize_unitConeTensorExchangeWithUnit_𝒜' :
    HasColimitsOfSize.{0, 0} 𝒜' :=
  hasColimitsOfSizeShrink 𝒜'

local instance hasColimitsOfSize_unitConeTensorExchangeWithUnit_𝒢' :
    HasColimitsOfSize.{0, 0} 𝒢' :=
  hasColimitsOfSizeShrink 𝒢'

local instance hasColimitsOfSize_unitConeTensorExchangeWithUnit_𝒮' :
    HasColimitsOfSize.{0, 0} 𝒮' :=
  hasColimitsOfSizeShrink 𝒮'

variable [HasDerivedCategory.{v₁} 𝒜] [HasDerivedCategory.{v₃} 𝒮]
  [HasDerivedCategory.{v₄} 𝒜'] [HasDerivedCategory.{v₆} 𝒮']
  [Abelian.HasFunctorialFlatResolution 𝒜] [Abelian.HasFunctorialFlatResolution 𝒮]
  [Abelian.HasFunctorialFlatResolution 𝒜'] [Abelian.HasFunctorialFlatResolution 𝒮']
  {i : 𝒜 ⥤ 𝒮} {j : 𝒜 ⥤ 𝒢} {r : 𝒢 ⥤ 𝒜} [i.Additive] [j.Additive] [r.Additive]
  (adj : j ⊣ r)
  {i' : 𝒜' ⥤ 𝒮'} {j' : 𝒜' ⥤ 𝒢'} {r' : 𝒢' ⥤ 𝒜'} [i'.Additive] [j'.Additive] [r'.Additive]
  (adj' : j' ⊣ r')
  {t : 𝒜 ⥤ 𝒜'} {s : 𝒮 ⥤ 𝒮'} {g : 𝒢 ⥤ 𝒢'} [t.Additive] [s.Additive] [g.Additive]
  (a : i ⋙ s ⟶ t ⋙ i') (c : t ⋙ j' ≅ j ⋙ g)
  [i.LaxMonoidal] [j.LaxMonoidal] [i'.LaxMonoidal] [j'.LaxMonoidal] [t.LaxMonoidal]
  [s.LaxMonoidal] [g.LaxMonoidal]
  [(i.mapHomologicalComplex (ComplexShape.up ℤ)).LaxMonoidal]
  [(j.mapHomologicalComplex (ComplexShape.up ℤ)).Monoidal]
  [(i'.mapHomologicalComplex (ComplexShape.up ℤ)).LaxMonoidal]
  [(j'.mapHomologicalComplex (ComplexShape.up ℤ)).Monoidal]
  [(t.mapHomologicalComplex (ComplexShape.up ℤ)).LaxMonoidal]
  [(s.mapHomologicalComplex (ComplexShape.up ℤ)).LaxMonoidal]
  [(g.mapHomologicalComplex (ComplexShape.up ℤ)).LaxMonoidal]
  {Li : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒮}
  (αi : DerivedCategory.Qh ⋙ Li ≅
    i.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  {Li' : DerivedCategory 𝒜' ⥤ DerivedCategory 𝒮'}
  (αi' : DerivedCategory.Qh ⋙ Li' ≅
    i'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  {Lt : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒜'}
  (γt : Q ⋙ Lt ≅ t.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
  {Ls : DerivedCategory 𝒮 ⥤ DerivedCategory 𝒮'} [Ls.CommShift ℤ]
  (γs : Q ⋙ Ls ≅ s.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q) [NatTrans.CommShift γs.hom ℤ]
  [Ls.LaxMonoidal] [Lt.LaxMonoidal]
  (e_ex : Li ⋙ Ls ⟶ Lt ⋙ Li')

/-- **Exchange of the tensor comparisons of derived cone triangles of units via computation
units.** On third vertices,
`μ_Ls ≫ Ls(d(X, Y)) ≫ ex(X ⊗ Y) = (ex(X) ⊗ e_ex(Y)) ≫ d'(Lt X, Lt Y) ≫ T'(μ_Lt X Y)`, where `d`,
`d'` are the tensor comparisons `unitConeTensorHom` of the whiskered units of `j ⊣ r` and
`j' ⊣ r'`, `T'` is the derived cone triangle of the second, and `ex` is the exchange
`DerivedCone.derivedConeTriangleExchangeWithUnit` of the derived cone triangles with comparisons
`a` and `DerivedCone.unitExchangeSnd adj adj' a c`. -/
theorem unitConeTensorHom_exchangeWithUnit_hom₃
    (hs : IsDegreewiseTensorator s) (hi : IsDegreewiseTensorator i)
    (hi' : IsDegreewiseTensorator i') (ht : IsDegreewiseTensorator t)
    (hg : IsDegreewiseTensorator g) (hj : IsDegreewiseTensorator j)
    (hj' : IsDegreewiseTensorator j')
    (ha : ∀ X Y : 𝒜,
      Functor.LaxMonoidal.μ s (i.obj X) (i.obj Y) ≫ s.map (Functor.LaxMonoidal.μ i X Y) ≫
          a.app (X ⊗ Y) =
        (a.app X ⊗ₘ a.app Y) ≫ Functor.LaxMonoidal.μ i' (t.obj X) (t.obj Y) ≫
          i'.map (Functor.LaxMonoidal.μ t X Y))
    (hc : ∀ X Y : 𝒜,
      Functor.LaxMonoidal.μ g (j.obj X) (j.obj Y) ≫ g.map (Functor.LaxMonoidal.μ j X Y) ≫
          c.inv.app (X ⊗ Y) =
        (c.inv.app X ⊗ₘ c.inv.app Y) ≫ Functor.LaxMonoidal.μ j' (t.obj X) (t.obj Y) ≫
          j'.map (Functor.LaxMonoidal.μ t X Y))
    (hμs : ∀ A B : CochainComplex 𝒮 ℤ,
      Functor.LaxMonoidal.μ Ls (Q.obj A) (Q.obj B) ≫ Ls.map (Functor.LaxMonoidal.μ Q A B) ≫
          γs.hom.app (A ⊗ B) =
        (γs.hom.app A ⊗ₘ γs.hom.app B) ≫
          Functor.LaxMonoidal.μ Q ((s.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
            ((s.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (s.mapHomologicalComplex (ComplexShape.up ℤ)) A B))
    (hμt : ∀ A B : CochainComplex 𝒜 ℤ,
      Functor.LaxMonoidal.μ Lt (Q.obj A) (Q.obj B) ≫ Lt.map (Functor.LaxMonoidal.μ Q A B) ≫
          γt.hom.app (A ⊗ B) =
        (γt.hom.app A ⊗ₘ γt.hom.app B) ≫
          Functor.LaxMonoidal.μ Q ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
            ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (ComplexShape.up ℤ)) A B))
    (he : ∀ P : CochainComplex 𝒜 ℤ,
      e_ex.app (Q.obj P) ≫ Li'.map (γt.hom.app P) ≫
          (objQNatIso i' Li' αi').hom.app ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) =
        Ls.map ((objQNatIso i Li αi).hom.app P) ≫
          γs.hom.app ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
          Q.map ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app P))
    (X Y : DerivedCategory 𝒜) :
    Functor.LaxMonoidal.μ Ls ((derivedConeTriangle (whiskeredUnit i adj)).obj X).obj₃
        (Li.obj Y) ≫
      Ls.map (((unitConeTensorHom adj αi).app X).app Y).hom₃ ≫
      ((derivedConeTriangleExchangeWithUnit (whiskeredUnit i adj) (whiskeredUnit i' adj') t s a
          (unitExchangeSnd adj adj' a c) (unitExchange_comm adj adj' a c) γt γs).app
        (X ⊗ Y)).hom₃ =
    (((derivedConeTriangleExchangeWithUnit (whiskeredUnit i adj) (whiskeredUnit i' adj') t s a
          (unitExchangeSnd adj adj' a c) (unitExchange_comm adj adj' a c) γt γs).app X).hom₃ ⊗ₘ
        e_ex.app Y) ≫
      (((unitConeTensorHom adj' αi').app (Lt.obj X)).app (Lt.obj Y)).hom₃ ≫
      ((derivedConeTriangle (whiskeredUnit i' adj')).map (Functor.LaxMonoidal.μ Lt X Y)).hom₃ := by
  have hA := mapHomologicalComplex_μ_comp_app_tensor t s a hs hi hi' ht ha
  have hC := mapHomologicalComplex_μ_comp_app_tensor (F := j) (F' := j') t g c.inv hg hj hj' ht hc
  have hB := unitChainB_unitExchangeSnd adj adj' a c hA hC
  exact derivedConeTensorHom_exchangeWithUnit_hom₃ (unitChainTensorData adj) Li
    (objQNatIso i Li αi) (unitChainTensorData adj') Li' (objQNatIso i' Li' αi') t s a
    (unitExchangeSnd adj adj' a c) (unitExchange_comm adj adj' a c) γt γs e_ex
    (mappingConeTriangleExchange_app_tensor_hom₃ (unitChainTensorData adj)
      (unitChainTensorData adj') t s a (unitExchangeSnd adj adj' a c)
      (unitExchange_comm adj adj' a c) hs hA hB)
    hμs hμt he X Y

end Langlands.DerivedTensorCone
