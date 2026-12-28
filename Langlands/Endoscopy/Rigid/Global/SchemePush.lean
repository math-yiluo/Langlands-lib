import Langlands.Endoscopy.Rigid.Global.SchemeRigidLift
import Langlands.Endoscopy.Rigid.Global.Commutative

/-! # Pushing a global rigid lift through a square of central subgroups -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy
open GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

section Square

variable {k : Type u} [Field k] {A B H J : GroupScheme (Spec (CommRingCat.of k))}
  {i : A ⟶ H} {j : B ⟶ J} {p : H ⟶ J} {r : A ⟶ B}

/-- A square of group schemes maps the specified point subgroup into the new one. -/
theorem maps_pointSubgroup (sq : i ≫ p = r ≫ j) {L : Type u} [Field L] [Algebra k L] :
    ∀ x ∈ pointSubgroup L i, H.affinePointsTarget p (CommAlgCat.of k L) x ∈ pointSubgroup L j := by
  rintro _ ⟨x, rfl⟩
  refine ⟨A.affinePointsTarget r (CommAlgCat.of k L) x, ?_⟩
  have h := congrArg (fun f => f.hom.hom) sq
  change (x ≫ r.hom.hom) ≫ j.hom.hom = (x ≫ i.hom.hom) ≫ p.hom.hom
  rw [Category.assoc, Category.assoc, show i.hom.hom ≫ p.hom.hom = r.hom.hom ≫ j.hom.hom from h]

end Square

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  {E : PExtension ιF} {Z G Z' G' Q : GroupScheme (Spec (CommRingCat.of F))}
  {i : Z ⟶ G} {j : Z' ⟶ G'} {f : G ⟶ G'} {r : Z ⟶ Z'} (sq : i ≫ f = r ≫ j)
  {v : Place F} {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}
  (L : LocalizingMap v E W)

local notation "K" => AlgebraicClosure F
local notation "A" => CommAlgCat.of F (AlgebraicClosure F)
local notation "Mv" => AlgebraicClosure (Completion v)
local notation "Av" => CommAlgCat.of (Completion v) (AlgebraicClosure (Completion v))

include sq in
theorem square_atCompletion (v : Place F) :
    atCompletion v i ≫ atCompletion v f = atCompletion v r ≫ atCompletion v j := by
  unfold atCompletion
  rw [← Functor.map_comp, ← Functor.map_comp, sq]

/-- Push the original global cocycle forward before any localization. -/
def schemePush (z : RigidCocycle E _ (pointSubgroup K i)) :
    RigidCocycle E _ (pointSubgroup K j) :=
  mapRigidCocycle E (G.affinePointsTarget f A) (affinePointsTarget_smul f)
    (maps_pointSubgroup sq) z

/-- Push the localized cocycle forward through the completed square. -/
def localSchemePush (z : Rigid.RigidCocycle W _ (pointSubgroup Mv (atCompletion v i))) :
    Rigid.RigidCocycle W _ (pointSubgroup Mv (atCompletion v j)) :=
  Rigid.mapRigidCocycle W ((baseChanged F (Completion v) G).affinePointsTarget (atCompletion v f) Av)
    (affinePointsTarget_smul (atCompletion v f)) (maps_pointSubgroup (square_atCompletion sq v)) z

/-- Naturality of localization on cocycles. -/
theorem localize_schemePush (z : RigidCocycle E _ (pointSubgroup K i)) :
    localizeCocycle L (schemeCoefficientMap ιF v j) (schemePush sq z) =
      localSchemePush sq (localizeCocycle L (schemeCoefficientMap ιF v i) z) := by
  apply Subtype.ext
  apply Subtype.ext
  exact funext fun w => localizePoint_target ιF v f (z.val.val (L.map w))

namespace SchemeRigidLift

variable {q : G ⟶ Q} {c : Cocycle Gal(AlgebraicClosure F/F)
  (Q.affinePoints (CommAlgCat.of F (AlgebraicClosure F)))} (z : SchemeRigidLift E i q c)

/-- The image in the target pair of a localized global lift. -/
def pushedAtPlace := localSchemePush sq (z.atPlace L)

theorem pushedAtPlace_apply (w : W.carrier) :
    (z.pushedAtPlace sq L).val.val w = localizePoint ιF v G'
      (G.affinePointsTarget f A (z.val.val.val (L.map w))) :=
  (localizePoint_target ιF v f _).symm

theorem pushedAtPlace_modCenter (hv : LocalBandH1Vanishes ιF v) (L' : LocalizingMap v E W) :
    Quotient.mk (centralSetoid W (pointSubgroup Mv (atCompletion v j))) (z.pushedAtPlace sq L) =
      Quotient.mk _ (z.pushedAtPlace sq L') := by
  unfold pushedAtPlace atPlace
  rw [← localize_schemePush, ← localize_schemePush]
  exact localizationModCenter_congr (schemeCoefficientMap ιF v j)
    (bandConjugate_of_localBandH1Vanishes hv L L') (schemePush sq z.val)

end SchemeRigidLift

end Langlands.Endoscopy.Rigid.Global
