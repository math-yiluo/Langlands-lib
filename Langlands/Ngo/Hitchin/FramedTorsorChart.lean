import Langlands.Ngo.Hitchin.IdentityFibreAtlas
import Langlands.Ngo.Hitchin.MarkedSectionFamily
import Langlands.Ngo.Hitchin.KostantRigidifiedAtlas

/-! # A chart of framed torsors and the corresponding Picard group -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.AlgebraicSpace.GroupIdentity

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {B : Scheme.{u}} (X : Over B) {k : Type u} [Field k] {b : Spec (.of k) ⟶ B}
  {C : Over X.left} (J : CommGroupScheme C.left) (a : Parameter X C (Over.mk b)) (x : Over.mk b ⟶ X)

/-- The map classifying the pullbacks of a framed torsor on the chart. -/
def framedChartMap {U : Over (Spec (.of k))} (P : rigidifiedFiber X J a x U) :
    (schemeYoneda _).obj U ⟶ rigidifiedClasses X J a x := uliftYonedaEquiv.symm P.cls

/-- A smooth scheme carrying a framed torsor giving an étale atlas,
with a quasi-compact family of ordinary sections of that torsor. -/
structure FramedTorsorChart where
  chart : Over (Spec (.of k))
  smooth : Smooth chart.hom
  family : rigidifiedFiber X J a x chart
  etale : IsEtale (framedChartMap X J a x family)
  surjective : IsSurjective (framedChartMap X J a x family)
  sections : (markedParameterTests X J a x).SectionFamily (U := chart) family.torsor.X

namespace FramedTorsorChart

variable [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (A : FramedTorsorChart X J a x)

attribute [local instance] commTest affineTest flatTest lfpTest

local notation "G" => rigidifiedGroups X J a x ⋙ CommGrpCat.toAddCommGrp
local notation "D" => markedParameterTests X J a x
local notation "Y" => schemeYoneda (Spec (CommRingCat.of k))

private theorem zero_iff {U T : Over (Spec (.of k))} (P : rigidifiedFiber X J a x U)
    (t : T ⟶ U) :
    (Y).map t ≫ framedChartMap X J a x P =
      (Y).map (Over.mkIdTerminal.from T) ≫ GroupIdentity.zero G ↔
        (D).HasFramedSection P t := by
  rw [← (uliftYonedaEquiv.{u+1} (F := rigidifiedClasses X J a x) (X := T)).injective.eq_iff]
  have : Flat ((GroupScheme.baseChange ((D).L.obj T).hom).obj (D).G).X.hom :=
    flatTest J _
  have : LocallyOfFinitePresentation ((GroupScheme.baseChange ((D).L.obj T).hom).obj (D).G).X.hom :=
    lfpTest J _
  rw [(D).hasFramedSection_iff P t, ← FramedTorsor.cls_eq_iff, eq_comm]
  simp only [uliftYonedaEquiv_comp, schemeYoneda]
  simp [uliftYonedaEquiv, GroupIdentity.zero, framedChartMap]
  rfl

/-- The classifying map has quasi-compact identity fibre inclusion, by
restricting the family of sections to the prescribed frame. -/
def identityFibre : IdentityFibreAtlas G := by
  let f := framedChartMap X J a x A.family
  let z := GroupIdentity.zero G
  let Z := A.etale.rep.pullback z
  let i := (Y).preimage (A.etale.rep.fst z)
  let p := A.etale.rep.snd z
  have hi : (Y).map i = A.etale.rep.fst z := Functor.map_preimage _ _
  have sq : IsPullback ((Y).map i) ((Y).map (Over.mkIdTerminal.from Z)) f z := by
    rw [Over.mkIdTerminal.hom_ext (Over.mkIdTerminal.from Z) p, hi]
    exact A.etale.rep.isPullback z
  refine ⟨A.chart, A.smooth, f, A.etale, A.surjective, Z, i, sq, ?_⟩
  have hz : Mono z := by
    constructor
    intro T u v _
    ext R r
    apply ULift.ext
    exact Over.mkIdTerminal.hom_ext _ _
  have : Mono i := (Y).mono_of_mono_map (sq.mono_fst_of_mono hz)
  have : IsAffineHom A.family.torsor.X.hom := A.family.torsor.affine
  apply A.sections.quasiCompact D (P := A.family) i
  intro V v
  rw [← zero_iff]
  constructor
  · rintro ⟨w, rfl⟩
    change (Y).map (w ≫ i) ≫ f = (Y).map _ ≫ z
    rw [Functor.map_comp, Category.assoc, sq.w, ← Category.assoc, ← Functor.map_comp]
    exact congrArg (fun t => (Y).map t ≫ z) (Over.mkIdTerminal.hom_ext _ _)
  · intro h
    obtain ⟨w, hw⟩ := (Y).map_surjective (sq.lift ((Y).map v) ((Y).map (Over.mkIdTerminal.from V)) h)
    exact ⟨w, (Y).map_injective (by rw [Functor.map_comp, hw]; exact sq.lift_fst _ _ _)⟩

variable (he : ∀ T, Function.Injective (markedEvaluation X J a x T))

/-- An étale atlas with immersed diagonal follows from the section family
and injective marked evaluation. -/
def atlas : SmoothEtaleAtlas (rigidifiedClasses X J a x) :=
  (A.identityFibre X J a x).toSmoothEtaleAtlas (rigidifiedGroupsForget X J a x)
    (rigidifiedClasses_isSheaf X J a x he)

/-- The smooth group scheme representing the rigidified Picard functor. -/
def representation : RigidifiedRepresentation X J a x :=
  .ofAtlas X J a x (A.atlas X J a x he) he

theorem separated : IsSeparated (A.representation X J a x he).group.X.hom :=
  RigidifiedRepresentation.ofAtlas_separated X J a x (A.atlas X J a x he) he

end FramedTorsorChart
end Langlands.Ngo.Hitchin

universe v w z
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.AlgebraicSpace (schemeYoneda)
namespace Langlands.Ngo
open Hitchin
namespace ToralTwist.KostantPair.Centralizer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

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
  {q : (GroupScheme.baseChange χ.left).obj (regularCentralizer (adjointAction G) sectionMap) ⟶
    universalCentralizer (adjointAction G)}
  (H : K.Centralizer q) (hg : GoodCharacteristic k p.base) (D : LineBundle S)

variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
  [P.IsReduced]
  (ha : ∀ d x, e.weightEquiv ((β d).val.weightEquiv x) = (α d).weightEquiv (e.weightEquiv x))

local notation "X₀" => Over.mk f
local notation "J₀" => lineGroup H D

variable {Ω : Type u} [Field Ω]
  {b : Spec (.of Ω) ⟶ Spec (.of k)} (a : Parameter (Over.mk f) (H.base.twistedBase D) (Over.mk b))
  (x : Over.mk b ⟶ Over.mk f) (hx : regularAt (Over.mk f) (H.base.twistedRegular D) a x = ⊤)

variable [Finite Θ] [SmoothOfRelativeDimension 1 (Over.mk f).hom] [IsProper (Over.mk f).hom]
  [GeometricallyConnected (Over.mk f).hom]

variable (E : FramedTorsorChart (Over.mk f) (H.lineGroup D) a x)

/-- For the twisted regular centralizer, a framed torsor chart supplies
the smooth rigidification at a regular marked parameter over a field. -/
def lineRigidifiedOfChart : RigidifiedRepresentation X₀ J₀ a x :=
  letI := H.lineGroup_affine D
  letI := H.lineGroup_smooth D
  E.representation X₀ J₀ a x (H.lineMarked_injective hg D ha a x hx)

theorem lineRigidifiedOfChart_separated :
    IsSeparated (H.lineRigidifiedOfChart hg D ha a x hx E).group.X.hom := by
  have := H.lineGroup_affine D
  have := H.lineGroup_smooth D
  exact E.separated X₀ J₀ a x (H.lineMarked_injective hg D ha a x hx)

end ToralTwist.KostantPair.Centralizer
end Langlands.Ngo
