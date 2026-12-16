import Langlands.GroupScheme.GLFrame.Transport
import Langlands.GroupScheme.TorsorPullbackComparison

/-! # The affine frame equivalence and coherent base change -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme.GLFrame

variable {r : ℕ} {R S : CommRingCat.{u}}

/-- The standard section evaluated at any affine test. -/
def Realization.standardPointAt (F : Realization.{u} r) (f : R ⟶ S) :
    Point ((F.functor R).obj (standard R r)) f :=
  (Category.id_comp f) ▸ restrictPoint f (F.standardPoint R)

/-- The frame equivalence, including its comparison with scalar extension.
The torsor coherences are equalities of underlying scheme maps. -/
structure Comparison (r : ℕ) extends Realization.{u} r where
  isEquivalence : ∀ R : CommRingCat.{u}, (functor R).IsEquivalence
  transport : Transport toRealization
  group_id : ∀ R : CommRingCat.{u}, groupIso (𝟙 R) r =
    eqToIso (congrArg (fun b => (baseChange b).obj (group R r)) (Spec.map_id R)) ≪≫
      baseChangeIdIso (group R r)
  group_comp : ∀ {R S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T),
    (baseChange (Spec.map g)).mapIso (groupIso f r) ≪≫ groupIso g r =
      Descent.pullbackComparison (Spec.map f) (Spec.map g) (Spec.map (f ≫ g))
        (Spec.map_comp f g).symm (group R r) ≪≫ groupIso (f ≫ g) r
  transport_id : ∀ {R : CommRingCat.{u}} (P : Projective R r),
    (schemeIso ((transport.iso (𝟙 R)).hom.app P)).hom.left ≫
      (schemeIso ((functor R).map (unit P))).hom.left =
        pullback.fst ((functor R).obj P).X.hom (Spec.map (𝟙 R))
  transport_comp : ∀ {R S T : CommRingCat.{u}} (P : Projective R r) (f : R ⟶ S) (g : S ⟶ T),
    (schemeIso ((pull g r).map ((transport.iso f).hom.app P))).hom.left ≫
      (schemeIso ((transport.iso g).hom.app ((extend f r).obj P))).hom.left =
        (((functor R).obj P).pullbackComparison (Spec.map f) (Spec.map g)
          (Spec.map (f ≫ g)) (Spec.map_comp f g).symm).iso.hom.left ≫
          (schemeIso ((transport.iso (f ≫ g)).hom.app P)).hom.left ≫
            (schemeIso ((functor T).map (comp P f g))).hom.left
  standard_point : ∀ {R S : CommRingCat.{u}} (f : R ⟶ S),
    point (standard R r) f (toRealization.standardPointAt f) = standardFrame f r

/-- The equivalence at one base, with the specified frame functor in the forward direction. -/
def Comparison.equivalence (F : Comparison.{u} r) (R : CommRingCat.{u}) :
    Projective R r ≌ Torsor R r :=
  letI := F.isEquivalence R
  (F.functor R).asEquivalence

/-- The affine equivalences exist simultaneously and commute coherently with base change. -/
def ComparisonStatement : Prop := ∀ r : ℕ, Nonempty (Comparison.{u} r)

end Langlands.GroupScheme.GLFrame
