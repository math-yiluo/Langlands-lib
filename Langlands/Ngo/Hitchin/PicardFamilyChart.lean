import Langlands.Ngo.Hitchin.PicardFamilyComponents
import Langlands.AlgebraicGeometry.EtaleFamilyDescent

/-!
# Picard component assignments on an étale parameter chart

A test of a chart and the corresponding composite test of the original
base give the same specialized parameter. This identifies the geometric
component groups and the assignments induced by torsor families.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.Geometry.EtalePullback
open Langlands.AlgebraicGeometry.EtaleFamilyComponents

universe u

namespace Langlands.Ngo.Hitchin

/-- Additive identifications at all geometric points above a chart. -/
abbrev ChartEquivs {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (H : Geometric Y → AddCommGrpCat.{u+1}) (K : Geometric Z → AddCommGrpCat.{u+1}) :=
  ∀ p, H p ≃+ K (p.map f)

/-- Read stalks on a chart in the geometric groups on the original base. -/
def chartStalks {Y Z : Scheme.{u}} {f : Y ⟶ Z}
    {H : Geometric Y → AddCommGrpCat.{u+1}} {K : Geometric Z → AddCommGrpCat.{u+1}}
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (d : StalkEquivs G H)
    (e : ChartEquivs f H K) : StalkEquivs G (K ∘ Geometric.map f) :=
  fun p => (d p).trans (e p)

variable {B : Scheme.{u}} (X : Over B) {A S : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) [Smooth J.X.hom]
  (a : Parameter X C A) (c : Parameter X C S) (f : S ⟶ A)
  (ha : GeometricCentralizersAffine X J a) (hc : GeometricCentralizersAffine X J c)

/-- The two descriptions of a geometric parameter index the same component
class. Heterogeneous equality allows for the different parenthesizations
of the composite maps to the ground scheme and to the coefficient space. -/
def IsPicardChartEquiv (e : ChartEquivs f.left (geometricPicardGroup X J c hc)
    (geometricPicardGroup X J a ha)) : Prop :=
  ∀ p z, HEq z (e p z)

/-- Restriction from the parameter space to an étale chart preserves
the component assignments of single torsors and of local families. -/
def PicardFamilyChartStatement : Prop :=
  ∀ (B : Scheme.{u}) (X : Over B) (A S : Over B) (C : Over X.left)
    (J : CommGroupScheme C.left) [Smooth J.X.hom]
    (a : Parameter X C A) (c : Parameter X C S) (f : S ⟶ A) [Etale f.left],
    (Over.pullback X.hom).map f ≫ a = c →
    ∀ (ha : GeometricCentralizersAffine X J a) (hc : GeometricCentralizersAffine X J c),
    Stable (picardFamilies X J a ha) ∧
    (∃! e, IsPicardChartEquiv X J a c f ha hc e) ∧
    ∀ e, IsPicardChartEquiv X J a c f ha hc e →
      (∀ V : S.left.Etale,
        (fun b : Values (geometricPicardGroup X J c hc) V => fun p t => e p (b p t)) ''
          picardFamilies X J c hc V =
        chartValues f.left V '' picardFamilies X J a ha ((siteMap f.left).obj V)) ∧
      ∀ (G : Sheaf S.left.smallEtaleTopology AddCommGrpCat.{u})
        (d : StalkEquivs G (geometricPicardGroup X J c hc)),
        RepresentsFamilies (picardFamilies X J c hc) d ↔
          RepresentsOn (picardFamilies X J a ha) f.left (G := G) (chartStalks d e)

end Langlands.Ngo.Hitchin
