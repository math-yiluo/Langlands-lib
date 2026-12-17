import Langlands.Ngo.Hitchin.RegularPicardSheaves
import Langlands.Ngo.Hitchin.PointedPicardExtension

/-!
# Extension of structure group on the regular base

For the two Picard component sheaves of Ngô §5.5, extension of structure
group on the geometric curves gives an epimorphism. On each pointed
chart it is compatible with both cocharacter projections.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Topology
open Langlands.AlgebraicGeometry.EtaleFamilyComponents
open Langlands.AlgebraicGeometry.EtaleRelationQuotient
open Langlands.Geometry.EtalePullback (restriction)

universe u v w d e

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} {X : Over B} {A S : Over B} {C : Over X.left}
  {J J' : CommGroupScheme C.left} [Smooth J.X.hom] [Smooth J'.X.hom]
  {a : Parameter X C A}

/-- Extension on every geometric component, evaluated on the assignments
of values of all sections. -/
def PicardComponentSheaf.IsExtension (i : J' ⟶ J)
    (F' : PicardComponentSheaf X J' a) (F : PicardComponentSheaf X J a)
    (g : F'.obj ⟶ F.obj) : Prop :=
  ∃ h, IsPicardExtensionMap i a F'.affine F.affine h ∧
    ∀ (U : A.left.Etale) (s : F'.obj.obj.obj (op U)) (p : Geometric A.left)
      (t : (Scheme.pointSmallEtale p.s).fiber.obj U),
      values F.stalks U (g.hom.app (op U) s) p t = h p (values F'.stalks U s p t)

/-- A specified restriction isomorphism agrees with the geometric
classes and cocharacter labels of the chart. -/
def PicardComponentSheaf.IsChartIso (F : PicardComponentSheaf X J a)
    (c : Parameter X C S) (f : S ⟶ A) [Etale f.left]
    (hc : GeometricCentralizersAffine X J c) {N : Type u} [AddCommGroup N]
    (q : GeometricComponentMaps (geometricPicardGroup X J c hc) N)
    (L : S.left → AddSubgroup N) (j : (restriction f.left _).obj F.obj ≅ sheaf L) : Prop :=
  ∃ e d, IsPicardChartEquiv X J a c f F.affine hc e ∧
    Identifies (picardFamilies X J c hc) q L d ∧
    RestrictionAgrees f.left F.stalks (G := sheaf L) (chartStalks d e) j

/-- The epimorphism of component sheaves is extension on geometric
curves and is the quotient comparison in every pointed description. -/
def RegularPicardExtensionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom] (T C : Over X.left)
    (π : T ⟶ C) [Surjective π.left] (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
    (P : Over X.left) [Etale P.hom] (a : Parameter X C A)
    (J J' : CommGroupScheme C.left) [Smooth J.X.hom] [Smooth J'.X.hom]
    [IsAffineHom J.X.hom] [GeometricallyConnected (J.X.hom ∣_ rs)] (i : J' ⟶ J),
    IsRelativeIdentityComponent J.toGrp (CommGroupScheme.groupHom i) →
    ∀ (I : Type v) (M : Type w) [AddCommGroup M] (N : Type u) [AddCommGroup N]
      [Module.Free ℤ N] [Module.Finite ℤ N] (R : RootDatum I M N)
      (G : Type d) [Group G] [Finite G] (ρ : Representation ℤ G N)
      (K : Type e) [Field K] [IsAlgClosed K] [CharZero K]
      (W₀ : (Multiplicative N →* Kˣ) → Subgroup G)
      (D : ∀ x, MarkedPicardModels X rs a π P J J' R ρ W₀ x),
    (∀ x, CompatibleTorusCharts i (D x).neutral.chart (D x).full.chart) →
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let c := regularParameter X rs a
    ∀ (F' : PicardComponentSheaf X J' c) (F : PicardComponentSheaf X J c),
      (∃! g, PicardComponentSheaf.IsExtension i F' F g) ∧
      ∀ g, PicardComponentSheaf.IsExtension i F' F g → Epi g ∧
        ∀ x : Over.mk (𝟙 _) ⟶ X,
          let p := (D x).label ∘ (D x).strata.label
          let b := pointedParameter X rs a π x
          let f := pointedToRegular X rs a π x
          let L' := neutralRelations ρ ∘ p
          let L := componentRelations ρ W₀ ∘ p
          ∃ (_ : Etale f.left) (j' : (restriction f.left _).obj F'.obj ≅ sheaf L')
            (j : (restriction f.left _).obj F.obj ≅ sheaf L),
            F'.IsChartIso b f (D x).neutral.affine (D x).neutral.q L' j' ∧
            F.IsChartIso b f (D x).full.affine (D x).full.q L j ∧
            Langlands.AlgebraicGeometry.EtaleRelationQuotient.projection L' ≫ j'.inv ≫
              (restriction f.left _).map g ≫ j.hom =
                Langlands.AlgebraicGeometry.EtaleRelationQuotient.projection L

end Langlands.Ngo.Hitchin
