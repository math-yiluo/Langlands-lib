import Langlands.Ngo.Hitchin.KostantDiscOrbit
import Langlands.Ngo.Hitchin.GeometricPuncture
import Langlands.Ngo.Hitchin.FiniteFrameCoverProof
import Langlands.Ngo.Hitchin.CameralLineChart
import Langlands.Ngo.Hitchin.TwistedTorusChartProof
import Langlands.Ngo.CameralTwistedFixedProof
import Langlands.Ngo.CameralTwistedRootProof
import Langlands.Ngo.CameralTwistedComparisonProof
import Langlands.Ngo.CameralDilationProof
import Langlands.Ngo.ToralTwistCoverProof

/-! # Geometric coverage by the pinned disc product -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.Stacks
open scoped CategoryTheory.MonObj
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

/-- The cameral chart on the full twisted centralizer, with the original
comparison along the Kostant section. -/
def lineChart {R : Over S} (t : ρ.F.obj (op R))
    (ht : ∀ Z : Over S, Function.Bijective fun j : Z ⟶ R => ρ.F.map j.op t) :
    RegularTorusChart (X := Over.mk f) (H.base.twistedRegular D) (H.base.twistedCover D)
      R (H.lineGroup D) M := by
  let E := K.cameralDataOfComparison hg ha twistedRegularOrbit cameralTwistedFixed
    cameralTwistedRoot cameralTwistedComparison H.comparison H.extension
  let J : CommGroupScheme A.base.bundle.left := { toGrp := K.centralizer, comm := H.comm }
  exact cameralLineChart (X := Over.mk f) (J := J) t E.evaluation E.charts H.base
    (StabilizerEvaluation.groupDilation H.scaling_spec) cameralDilation twistedTorusChart ht
    (toralTwistWeyl f ρ α A).some D

include hg in
/-- The regular part of the line-twisted cover is surjective. -/
theorem lineCover_surjective : Surjective ((H.base.twistedCover D).left ∣_ H.base.twistedRegular D) := by
  have hg' : GoodCharacteristic k (p.base.map e) := by
    rwa [GoodCharacteristic, coxeterBound_map]
  have := (toralTwistCover k P _ hg' f ρ α A).2.2.1
  have : Surjective (H.base.twistedCover D).left := twistedMap_surjective H.base.cover_equivariant D
  exact MorphismProperty.of_isPullback (P := @Surjective) (isPullback_morphismRestrict ..).flip this

open FamilyDisc

variable [Finite Θ] [IsAlgClosed k]
  [SmoothOfRelativeDimension 1 (Over.mk f).hom] [IsSeparated (Over.mk f).hom]
variable (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
variable (s : Finset (Over.mk f).left) (δ : ∀ x : s, Coordinate (k := k) (Over.mk f) x.val)
variable (hs : ∀ x : s, IsClosed ({x.val} : Set (Over.mk f).left))
variable (a : Parameter (Over.mk f) (H.base.twistedBase D) (test (CommAlgCat.of k Ω)))
variable (Y : H.lineHiggsFiber hg D a) (hi : H.lineRegularAway D (CommAlgCat.of k Ω) s hs a)

include hg ha hi in
/-- On the geometric curve every centralizer torsor at every puncture has a
section. The outer frame scheme is obtained from the finite twisting torsor. -/
theorem linePunctureSections : DiscProduct.PunctureSections (k := k) (Over.mk f)
    (CommAlgCat.of k Ω) s δ a (H.lineGroup D) := by
  obtain ⟨R, t, _, _, hR, ht⟩ := (EtaleRightTorsor.finiteFrameCover (X := S) Θ).1 ρ
  have := H.lineCover_surjective hg D
  apply DiscProduct.geometricPunctureSections (Over.mk f) Ω s δ hs a (H.lineChart hg D ha t ht)
  rintro _ ⟨y, rfl⟩
  exact hi y

include ha hi in
/-- Gluing modifications of a reference pair and acting by global torsors
reaches every geometric object in the pinned Hitchin fibre. -/
theorem geometricProduct_essSurj :
    (H.lineProductMap hg D (CommAlgCat.of k Ω) s δ hs a Y).EssSurj :=
  H.lineProductMap_essSurj hg D _ s δ hs a Y hi (H.linePunctureSections hg D ha Ω s δ hs a hi)

end ToralTwist.KostantPair.Centralizer
end Langlands.Ngo
