import Langlands.Ngo.Hitchin.KostantGeometricProduct
import Langlands.Ngo.Hitchin.RigidifiedField
import Langlands.Ngo.Hitchin.AdaptedLineFrames

/-! # Rigidity for the line-twisted regular centralizer -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.AlgebraicSpace (schemeYoneda)
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u v w z

namespace Langlands.Ngo
open Hitchin
namespace ToralTwist.KostantPair.Centralizer

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {P : RootDatum I M N} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {Θ : Type v} [Group Θ]
  {ρ : EtaleRightTorsor S Θ} {α : Θ →* P.Aut} {A : ToralTwist f ρ α}
  {β : Θ →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {sectionMap : toralBase k p.rootDatum ⟶ vectorScheme G}
  {K : KostantPair p e A B V W U χ sectionMap}
  {q : (baseChange χ.left).obj (regularCentralizer (adjointAction G) sectionMap) ⟶
    universalCentralizer (adjointAction G)}
  (H : K.Centralizer q) (hg : GoodCharacteristic k p.base) (D : LineBundle S)

variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
  [P.IsReduced]
  (ha : ∀ d x, e.weightEquiv ((β d).val.weightEquiv x) = (α d).weightEquiv (e.weightEquiv x))

local notation "X₀" => Over.mk f
local notation "rs₀" => ToralTwist.Dilation.twistedRegular (Centralizer.base H) D
local notation "π₀" => ToralTwist.Dilation.twistedCover (Centralizer.base H) D
local notation "J₀" => lineGroup H D

variable {Ω : Type u} [Field Ω]
  {b : Spec (.of Ω) ⟶ Spec (.of k)} (a : Parameter (Over.mk f) (H.base.twistedBase D) (Over.mk b))
  (x : Over.mk b ⟶ Over.mk f) (hx : regularAt (Over.mk f) (H.base.twistedRegular D) a x = ⊤)

/-- The comparison on the regular locus extends to an evaluation on the
whole cameral curve whenever the parameter admits adapted frames. -/
theorem lineChart_extends {L : Over S} (s : ρ.F.obj (op L))
    (hs : ∀ Z : Over S, Function.Bijective fun j : Z ⟶ L => ρ.F.map j.op s)
    (Fr : AdaptedFrames rs₀ a D) :
    ∃ v : TorusEvaluation X₀ π₀ L J₀ M a, v.Extends (H.lineChart hg D ha s hs) := by
  let E := K.cameralDataOfComparison hg ha twistedRegularOrbit cameralTwistedFixed
    cameralTwistedRoot cameralTwistedComparison H.comparison H.extension
  let J : CommGroupScheme A.base.bundle.left := { toGrp := K.centralizer, comm := H.comm }
  let W₀ := (toralTwistWeyl f ρ α A).some
  let v := AdaptedFrames.evaluation (X := Over.mk f) (J := J) (a := a)
    s H.base D E.evaluation (StabilizerEvaluation.groupDilation H.scaling_spec) Fr E.charts
    cameralDilation twistedTorusChart hs W₀
  exact ⟨v, AdaptedFrames.evaluation_extends (X := Over.mk f) (J := J) (a := a)
    s H.base D E.evaluation (StabilizerEvaluation.groupDilation H.scaling_spec) Fr E.charts
    cameralDilation twistedTorusChart hs W₀⟩

variable [Finite Θ] [SmoothOfRelativeDimension 1 (Over.mk f).hom] [IsProper (Over.mk f).hom]
  [GeometricallyConnected (Over.mk f).hom]

include hg ha hx in
/-- A section of the actual twisted regular centralizer is determined by its
value at the regular mark after every change of the field-valued parameter. -/
theorem lineMarked_injective (R : Over (Spec (.of Ω))) :
    Function.Injective (markedEvaluation X₀ J₀ a x R) := by
  have : Smooth (X₀).hom := SmoothOfRelativeDimension.smooth 1 (X₀).hom
  have : GeometricallyIntegral (X₀).hom :=
    Langlands.AlgebraicGeometry.geometricallyIntegral_of_smooth_geometricallyConnected _
  let y : (family X₀ (Over.mk b)).left ⟶ Spec (.of Ω) := projection X₀ (Over.mk b)
  have : IsIntegral (family X₀ (Over.mk b)).left := GeometricallyIntegral.isIntegral_of_subsingleton y
  have hg' : GoodCharacteristic k (p.base.map e) := by
    rwa [GoodCharacteristic, coxeterBound_map]
  obtain ⟨_, _, _, _⟩ := toralTwistCover k P _ hg' f ρ α A
  have : IsFinite (π₀).left := twistedMap_finite H.base.cover_equivariant D
  have : Flat (π₀).left := twistedMap_flat H.base.cover_equivariant D
  have : Surjective (π₀).left := twistedMap_surjective H.base.cover_equivariant D
  have : Etale ((π₀).left ∣_ rs₀) := H.base.twistedCover_etale D
  have := H.lineGroup_affine D
  obtain ⟨L, s, _, _, _, hs⟩ := (EtaleRightTorsor.finiteFrameCover (X := S) Θ).1 ρ
  have hne : (regularOpen X₀ rs₀ a : Set (family X₀ (Over.mk b)).left).Nonempty := by
    obtain ⟨r⟩ := (inferInstance : Nonempty (Spec (.of Ω)))
    exact ⟨mark X₀ x r, show r ∈ regularAt X₀ rs₀ a x by rw [hx]; trivial⟩
  obtain ⟨Fr⟩ := AdaptedFrames.nonempty_of_curve X₀ b rs₀ a D hne
  obtain ⟨v, hv⟩ := H.lineChart_extends hg D ha a s hs Fr
  exact v.field_injective (t := b) (H := H.lineChart hg D ha s hs) hv x hx R

include hg ha hx in
/-- Uniqueness of morphisms of framed torsors for the twisted centralizer. -/
theorem lineRigidified_thin (R : Over (Spec (.of Ω))) (L L' : rigidifiedFiber X₀ J₀ a x R) :
    Subsingleton (L ⟶ L') := by
  have := H.lineGroup_smooth D
  exact (rigidified_thin_iff X₀ J₀ a x R).mpr (H.lineMarked_injective hg D ha a x hx R) L L'

/-- Turn a smooth multiplicative representation of the classes of framed
torsors into the full rigidified presentation over the field. -/
def lineRigidified (Q : CommGroupScheme (Spec (.of Ω))) (hQ : Smooth Q.X.hom)
    (i : rigidifiedClasses X₀ J₀ a x ≅ (schemeYoneda (Spec (.of Ω))).obj Q.X)
    (hm : ∀ (R : Over (Spec (.of Ω))) (L L' : rigidifiedFiber X₀ J₀ a x R),
      ∃ F : FppfTorsor.ContractedProduct L.torsor L'.torsor,
        rigidifiedValue X₀ J₀ a x (P := Q) i (L.product L' F) =
          rigidifiedValue X₀ J₀ a x (P := Q) i L * rigidifiedValue X₀ J₀ a x (P := Q) i L') :
    RigidifiedRepresentation X₀ J₀ a x :=
  .ofEvaluation X₀ J₀ a x (H.lineMarked_injective hg D ha a x hx) Q hQ i hm

end ToralTwist.KostantPair.Centralizer
end Langlands.Ngo
