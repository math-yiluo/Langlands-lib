import Langlands.Ngo.Hitchin.FramedPicardModel
import Langlands.Ngo.Hitchin.KostantRigidified
import Langlands.Ngo.Hitchin.UnframedPicardModelProof
import Langlands.Ngo.Hitchin.FramingProjectionProof

/-! # Smooth framed Picard models on marked geometric fibres -/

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

namespace Hitchin

variable {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω]
  {X : Over (Spec (.of k))} {C : Over X.left} {J₀ : CommGroupScheme C.left}
  [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom] {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}

local notation "Y" => Over.mk (projection X (Over.mk t))
local notation "J" => centralizer X J₀ p

/-- The section bound suffices for the geometry of the forgetful map for any
choice of representations. -/
theorem framingProjection_of_sections (h : SectionsEmbedInFiniteEtale Y J)
    (P : UnframedPicardRepresentation Y J) (R : RigidifiedRepresentation X J₀ p x) :
    HasFramingProjection X J₀ p x P R :=
  framingProjection k Ω X J₀ p x J (𝟙 J) (by infer_instance)
    h.locallyConstant P R

variable [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]

local instance : SmoothOfRelativeDimension 1 (Y).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst t X.hom))
local instance : IsProper (Y).hom := inferInstanceAs (IsProper (pullback.fst t X.hom))
local instance : GeometricallyConnected (Y).hom :=
  inferInstanceAs (GeometricallyConnected (pullback.fst t X.hom))
local instance : Smooth (J).X.hom := centralizer_smooth X J₀ p
local instance : IsAffineHom (J).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ p.left ‹IsAffineHom J₀.X.hom›

/-- Obtain the framed model from the general unframed Picard premise. -/
def rigidifiedOfSections (prem : UnframedPicardPremise.{u})
    (he : ∀ T, Function.Injective (markedEvaluation X J₀ p x T))
    (h : SectionsEmbedInFiniteEtale Y J) : RigidifiedRepresentation X J₀ p x := by
  exact (rigidified_of_unframed he (prem Y J h).some h).some

/-- Pull back the section bound along a generically invertible comparison. -/
theorem sectionBound_of_comparison {K : CommGroupScheme (family X (Over.mk t)).left}
    (j : (J) ⟶ K) (V : (family X (Over.mk t)).left.Opens)
    (hV : (V : Set (family X (Over.mk t)).left).Nonempty)
    (hj : IsIso ((CommGroupScheme.baseChange V.ι).map j))
    (hK : FiniteEtaleSections Y K) : SectionsEmbedInFiniteEtale Y J := by
  exact (unframedPicardOfComparison Y J j V hV hj hK).1

end Hitchin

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

variable [Finite Θ] [SmoothOfRelativeDimension 1 (Over.mk f).hom] [IsProper (Over.mk f).hom]
  [GeometricallyConnected (Over.mk f).hom]

variable [IsAlgClosed Ω]
local notation "Y" => Over.mk (Hitchin.projection X₀ (Over.mk b))
local notation "J" => Hitchin.centralizer X₀ J₀ a

/-- Rigidify the actual line-twisted regular centralizer using the section bound. -/
def lineRigidifiedOfSections (prem : UnframedPicardPremise.{u})
    (h : SectionsEmbedInFiniteEtale Y J) : RigidifiedRepresentation X₀ J₀ a x := by
  letI := H.lineGroup_smooth D
  letI := H.lineGroup_affine D
  exact rigidifiedOfSections prem (H.lineMarked_injective hg D ha a x hx) h

/-- A comparison invertible on the regular open with finite étale sections on
the target gives the framed Picard scheme, subject to unframed representability. -/
def lineRigidifiedOfComparison (prem : UnframedPicardPremise.{u})
    {G' : CommGroupScheme (family X₀ (Over.mk b)).left} (j : (J) ⟶ G')
    (hj : IsIso ((CommGroupScheme.baseChange (regularOpen X₀ rs₀ a).ι).map j))
    (hG : FiniteEtaleSections Y G') : RigidifiedRepresentation X₀ J₀ a x := by
  letI := H.lineGroup_smooth D
  letI := H.lineGroup_affine D
  have hne : (regularOpen X₀ rs₀ a : Set (family X₀ (Over.mk b)).left).Nonempty := by
    let r := IsLocalRing.closedPoint Ω
    exact ⟨mark X₀ x r, show r ∈ regularAt X₀ rs₀ a x by rw [hx]; trivial⟩
  exact H.lineRigidifiedOfSections hg D ha a x hx prem
    (sectionBound_of_comparison j (regularOpen X₀ rs₀ a) hne hj hG)

end ToralTwist.KostantPair.Centralizer
end Langlands.Ngo
