import Langlands.Ngo.Hitchin.CocharacterInterpolation
import Langlands.Ngo.Hitchin.ComponentSheaves
import Langlands.GroupScheme.RelativeIdentityComponent

/-!
# The two Picard component sheaves on the pointed Hitchin base

Ngô §§5.5.1–4, from the geometric maps of §4.10.3. The neutral and full
models are compared with the étale quotients through actual families of
torsors, and the map between the quotients is specified on cocharacters.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Topology
open Langlands.AlgebraicGeometry.EtaleFamilyComponents
open Langlands.AlgebraicGeometry.EtaleRelationQuotient

universe u v w d e

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {T C : Over X.left}
  (rs : C.left.Opens) (π : T ⟶ C) (P : Over X.left) (a : Parameter X C A)
  (x : A ⟶ X) (b : A.left ⟶ T.left) (w : A.left ⟶ P.left)
  {I : Type v} {M : Type w} [AddCommGroup M] {N : Type u} [AddCommGroup N]
  (R : RootDatum I M N) (J : CommGroupScheme C.left) [Smooth J.X.hom]

/-- Geometric input for a single model. The maps on individual curves
are tested by modifications, with no relative component sheaf assumed. -/
structure PicardModel where
  chart : RegularTorusChart rs π P J M
  affine : GeometricCentralizersAffine X J a
  connected : GeometricallyConnected (markedGroup X J a x).X.hom
  rigidified : Nonempty (RigidifiedRepresentation X J a x)
  q : GeometricComponentMaps (geometricPicardGroup X J a affine) N
  modification : MatchesGeometricModifications X a x b w R chart affine q

variable {X rs π P a x b w R J} (D : PicardModel X rs π P a x b w R J)
  {G : Type d} [Group G] (ρ : Representation ℤ G N) {K : Type e} [Field K]
  (p : A.left → Subgroup G × Subgroup G)

/-- The cocharacter map is surjective and induces the prescribed inclusion
on points of the dual groups over `K`. -/
def HasDualImage {F : Geometric A.left → AddCommGrpCat.{u+1}} (q : GeometricComponentMaps F N)
    (L : Subgroup G × Subgroup G → Set (Multiplicative N →* Kˣ)) : Prop :=
  ∀ t : Geometric A.left, Function.Surjective (q t) ∧
    {κ : Multiplicative N →* Kˣ | ∃ χ : Multiplicative (F t) →* Kˣ,
      χ.comp (q t).toMultiplicative = κ} = L (p (t.s (IsLocalRing.closedPoint t.K)))

/-- Cocharacters are realized by global torsors, the étale quotient
realizes the sheaf of components, and its variation is given by the
subgroup pairs. -/
def PicardModel.DescribedBy (L : Subgroup G × Subgroup G → AddSubgroup N) : Prop :=
  (∀ ν : N, ∃ F : Picard X J a, ∀ U : A.left.Etale,
    picardValues X J a D.affine U
      ((FppfTorsor.reindex J.toGrp (testCurveMap X a ((Scheme.Etale.forget A.left).obj U))).obj F)
        = label D.q U ν) ∧
  PresentsGeometricComponents D.q (L ∘ p) ∧
  Realizes (picardFamilies X J a D.affine) D.q (L ∘ p) ∧
  ComponentQuotientOnStrata ρ p L

/-- On the pointed base, the individual cocharacter formulas for the
two models give the relative component sheaves and their quotient map. -/
def PointedPicardSheavesStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
    (A : Over (Spec (CommRingCat.of k))) (T C : Over X.left)
    (π : T ⟶ C) (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
    (P : Over X.left) [Etale P.hom] (a : Parameter X C A)
    (x : Over.mk (𝟙 _) ⟶ X) (r : Spec (CommRingCat.of k) ⟶ P.left), r ≫ P.hom = x.left →
    let S := pointedSpace X rs a π x
    let c := pointedParameter X rs a π x
    let z := fixedMark X x S
    let b := pointedToralLift X rs a π x
    let w := S.hom ≫ r
    ∀ (J J' : CommGroupScheme C.left) [Smooth J.X.hom] [Smooth J'.X.hom]
      [IsAffineHom J.X.hom] (ι : J'.toGrp ⟶ J.toGrp), IsRelativeIdentityComponent J.toGrp ι →
    ∀ (I : Type v) (M : Type w) [AddCommGroup M] (N : Type u) [AddCommGroup N]
      [Module.Free ℤ N] [Module.Finite ℤ N] (R : RootDatum I M N)
      (D : PicardModel X rs π P c z b w R J) (D' : PicardModel X rs π P c z b w R J')
      (S' : FrontierStratification S.left) (G : Type d) [Group G] [Finite G]
      (ρ : Representation ℤ G N) (K : Type e) [Field K] [IsAlgClosed K] [CharZero K]
      (W₀ : (Multiplicative N →* Kˣ) → Subgroup G)
      (F : S'.Index → Subgroup G × Subgroup G), Monotone F →
    let p := F ∘ S'.label
    HasDualImage (A := S) p D'.q (fun Q =>
      (Local.fixedDualPoints (ρ.comp Q.2.subtype) K : Set (Multiplicative N →* Kˣ))) →
    HasDualImage (A := S) p D.q (componentDualPoints ρ W₀) →
      D'.DescribedBy ρ p (neutralRelations ρ) ∧
      D.DescribedBy ρ p (componentRelations ρ W₀) ∧
      ∃! q : neutralComponentSheaf ρ p ⟶ componentSheaf ρ W₀ p,
        Epi q ∧ Langlands.AlgebraicGeometry.EtaleRelationQuotient.projection
            (neutralRelations ρ ∘ p) ≫ q =
          Langlands.AlgebraicGeometry.EtaleRelationQuotient.projection (componentRelations ρ W₀ ∘ p)

end Langlands.Ngo.Hitchin
