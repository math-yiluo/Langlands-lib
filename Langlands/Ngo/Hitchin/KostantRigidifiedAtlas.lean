import Langlands.Ngo.Hitchin.KostantRigidified
import Langlands.Ngo.Hitchin.FramedDescent
import Langlands.Ngo.Hitchin.RigidifiedSpace
import Langlands.AlgebraicGeometry.Sites.EtaleFppfComparison

/-! # The rigidified Picard group from a smooth atlas over a field -/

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
namespace Hitchin.RigidifiedRepresentation

variable {B : Scheme.{u}} (X : Over B) {k : Type u} [Field k] {b : Spec (.of k) ⟶ B}
  {C : Over X.left} (J : CommGroupScheme C.left) (a : Parameter X C (Over.mk b)) (x : Over.mk b ⟶ X)
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (U : SmoothEtaleAtlas (rigidifiedClasses X J a x))
  (he : ∀ T, Function.Injective (markedEvaluation X J a x T))

/-- The sheaf condition needed for the atlas follows from marked injectivity. -/
def ofAtlas : RigidifiedRepresentation X J a x :=
  ofSpace X J a x U ((rigidifiedClasses_isSheaf X J a x he).of_le
    (Langlands.AlgebraicGeometry.Sites.etaleTopologyOver_le_fppfTopologyOver _)) he

theorem ofAtlas_separated : IsSeparated (ofAtlas X J a x U he).group.X.hom :=
  ofSpace_separated X J a x U ((rigidifiedClasses_isSheaf X J a x he).of_le
    (Langlands.AlgebraicGeometry.Sites.etaleTopologyOver_le_fppfTopologyOver _)) he

end Hitchin.RigidifiedRepresentation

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
local notation "J₀" => lineGroup H D

variable {Ω : Type u} [Field Ω]
  {b : Spec (.of Ω) ⟶ Spec (.of k)} (a : Parameter (Over.mk f) (H.base.twistedBase D) (Over.mk b))
  (x : Over.mk b ⟶ Over.mk f) (hx : regularAt (Over.mk f) (H.base.twistedRegular D) a x = ⊤)

variable [Finite Θ] [SmoothOfRelativeDimension 1 (Over.mk f).hom] [IsProper (Over.mk f).hom]
  [GeometricallyConnected (Over.mk f).hom]

include hg ha hx in
/-- The rigidified classes for the twisted regular centralizer form an fppf
sheaf over the field of the marked parameter. -/
theorem lineRigidified_isSheaf :
    CategoryTheory.Presheaf.IsSheaf (Scheme.fppfTopology.over (Spec (.of Ω)))
      (rigidifiedClasses X₀ J₀ a x) := by
  have := H.lineGroup_affine D
  have := H.lineGroup_smooth D
  exact rigidifiedClasses_isSheaf X₀ J₀ a x (H.lineMarked_injective hg D ha a x hx)

variable (E : SmoothEtaleAtlas (rigidifiedClasses (Over.mk f) (H.lineGroup D) a x))

/-- Given an étale atlas by a smooth scheme and an immersed diagonal,
obtain the smooth commutative group representing the rigidification. -/
def lineRigidifiedOfAtlas : RigidifiedRepresentation X₀ J₀ a x :=
  letI := H.lineGroup_affine D
  letI := H.lineGroup_smooth D
  .ofAtlas X₀ J₀ a x E (H.lineMarked_injective hg D ha a x hx)

theorem lineRigidifiedOfAtlas_separated :
    IsSeparated (H.lineRigidifiedOfAtlas hg D ha a x hx E).group.X.hom := by
  have := H.lineGroup_affine D
  have := H.lineGroup_smooth D
  exact RigidifiedRepresentation.ofAtlas_separated X₀ J₀ a x E
    (H.lineMarked_injective hg D ha a x hx)

end ToralTwist.KostantPair.Centralizer
end Langlands.Ngo
