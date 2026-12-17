import Langlands.Ngo.Hitchin.PointedPicardSheaves
import Langlands.Ngo.Hitchin.RegularNeutralComparison
import Langlands.Ngo.Hitchin.PicardFamilyChart
import Langlands.AlgebraicGeometry.EtaleFamilyComponentMap

/-!
# The two component sheaves on the generically regular base

Ngô §5.5. The pointed spaces for the varying marks cover the regular
base over an algebraically closed field. The component sheaves there
restrict to the cocharacter quotients on every pointed chart.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Topology
open Langlands.AlgebraicGeometry.EtaleFamilyComponents
open Langlands.AlgebraicGeometry.EtaleRelationQuotient

universe u v w d e

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {A S : Over B} {C T : Over X.left}
  (J : CommGroupScheme C.left) [Smooth J.X.hom] (a : Parameter X C A)

/-- A sheaf on the parameter scheme with the geometric groups and the
section condition determined by the unframed torsor families. -/
structure PicardComponentSheaf where
  affine : GeometricCentralizersAffine X J a
  obj : Sheaf A.left.smallEtaleTopology AddCommGrpCat.{u}
  stalks : StalkEquivs obj (geometricPicardGroup X J a affine)
  sections : RepresentsFamilies (picardFamilies X J a affine) stalks

section

variable {X J a}

/-- The restriction to the chart agrees with a cocharacter quotient,
compatibly with all component assignments and the specified labels. -/
def PicardComponentSheaf.RestrictsBy (F : PicardComponentSheaf X J a)
    (c : Parameter X C S) (f : S ⟶ A) [Etale f.left]
    (hc : GeometricCentralizersAffine X J c) {N : Type u} [AddCommGroup N]
    (q : GeometricComponentMaps (geometricPicardGroup X J c hc) N)
    (L : S.left → AddSubgroup N) : Prop :=
  ∃ e d, IsPicardChartEquiv X J a c f F.affine hc e ∧
    Identifies (picardFamilies X J c hc) q L d ∧
    ∃! i, RestrictionAgrees f.left F.stalks (G := sheaf L) (chartStalks d e) i

end

/-- Forget the toral lift and regard the resulting parameter as a point
of the generically regular base. -/
def pointedToRegular [Smooth X.hom] (rs : C.left.Opens) (a : Parameter X C A)
    (π : T ⟶ C) (x : Over.mk (𝟙 B) ⟶ X) : pointedSpace X rs a π x ⟶ regularBase X rs a :=
  Over.homMk (forgetToRegular X rs a π (fixedMark X x A)) (by
    change forgetToRegular X rs a π (fixedMark X x A) ≫
      (genericallyRegular X rs a).ι ≫ A.hom = forgetLift X rs a π (fixedMark X x A) ≫ A.hom
    rw [forgetToRegular, Category.assoc, Scheme.homOfLE_ι_assoc, forgetLift, Category.assoc])

/-- The models and the geometric cocharacter formulas at one mark.
No sheaf on the regular base or the pointed chart is part of the data. -/
structure MarkedPicardModels (rs : C.left.Opens) (a : Parameter X C A) (π : T ⟶ C)
    (P : Over X.left) (J J' : CommGroupScheme C.left) [Smooth J.X.hom] [Smooth J'.X.hom]
    {I : Type v} {M : Type w} [AddCommGroup M] {N : Type u} [AddCommGroup N]
    (R : RootDatum I M N) {G : Type d} [Group G] (ρ : Representation ℤ G N)
    {K : Type e} [Field K] (W₀ : (Multiplicative N →* Kˣ) → Subgroup G)
    (x : Over.mk (𝟙 B) ⟶ X) where
  r : B ⟶ P.left
  lift : r ≫ P.hom = x.left
  strata : FrontierStratification (pointedSpace X rs a π x).left
  label : strata.Index → Subgroup G × Subgroup G
  mono : Monotone label
  full : PicardModel X rs π P (pointedParameter X rs a π x)
    (fixedMark X x (pointedSpace X rs a π x)) (pointedToralLift X rs a π x)
    ((pointedSpace X rs a π x).hom ≫ r) R J
  neutral : PicardModel X rs π P (pointedParameter X rs a π x)
    (fixedMark X x (pointedSpace X rs a π x)) (pointedToralLift X rs a π x)
    ((pointedSpace X rs a π x).hom ≫ r) R J'
  fullDual : HasDualImage (A := pointedSpace X rs a π x) (label ∘ strata.label) full.q
    (componentDualPoints ρ W₀)
  neutralDual : HasDualImage (A := pointedSpace X rs a π x) (label ∘ strata.label) neutral.q
    (fun Q => (Local.fixedDualPoints (ρ.comp Q.2.subtype) K : Set (Multiplicative N →* Kˣ)))

/-- Global realizations of both component sheaves with their restrictions
to all the pointed charts of the given family. -/
def RegularPicardSheavesStatement : Prop :=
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
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let c := regularParameter X rs a
    (Nonempty (PicardComponentSheaf X J c) ∧ Nonempty (PicardComponentSheaf X J' c)) ∧
    ∀ (F : PicardComponentSheaf X J c) (F' : PicardComponentSheaf X J' c) (x : Over.mk (𝟙 _) ⟶ X),
      let p := (D x).label ∘ (D x).strata.label
      let b := pointedParameter X rs a π x
      let f := pointedToRegular X rs a π x
      ∃ _ : Etale f.left,
        F.RestrictsBy b f (D x).full.affine (D x).full.q (componentRelations ρ W₀ ∘ p) ∧
        F'.RestrictsBy b f (D x).neutral.affine (D x).neutral.q (neutralRelations ρ ∘ p)

end Langlands.Ngo.Hitchin
