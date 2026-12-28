import Langlands.Endoscopy.Weighted.PicardDegreeTwists
import Langlands.Ngo.Hitchin.MarkedClassExtension
import Langlands.Ngo.Hitchin.PicardModificationProof

/-! # Realizing Picard twists by modifications at a rational mark -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme GaloisPoint GaloisPointComparison IdentityComponent
open Langlands.Ngo.Hitchin
open Langlands.AlgebraicGeometry.ComponentConstant (representative)
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000
universe u v w
open Nonstandard ToralMonodromy

namespace PicardFibre
variable {k : Type u} [Field k]
local notation "Ω" => AlgebraicClosure k
local notation "q" => baseMap k Ω
variable {B : Scheme.{u}} {s : Spec (CommRingCat.of k) ⟶ B}
    {X : Over B} {C : Over X.left} {J : CommGroupScheme C.left}
    {a : Parameter X C (Over.mk s)} (x : Over.mk s ⟶ X)
local notation "t" => Over.mk (q)
local notation "Y" => testCurve X (Over.mk s) (t)
local notation "H" => testCentralizer X J a (t)

/-- Extend an unframed torsor to the algebraic closure and choose a frame there. -/
def geometricFrame (F : Picard X J a) : rigidifiedFiber X J a x (t) := by
  let U := (FppfTorsor.reindex J.toGrp (testCurveMap X a (t))).obj F
  let z := testProjection (Over.mk s) (t) ≫ x
  let Q := U.pullback (mark X z)
  let y := (Q.X.hom.surjective (IsLocalRing.closedPoint Ω)).choose
  exact ⟨U, (framingEquiv X J (testParameter X a (t)) z U).symm
    (representative Q.X (.mk y))⟩

/-- All conjugates have the same underlying torsor, up to isomorphism. -/
def geometricFrameIso (F : Picard X J a) (g : Gal(Ω/k)) :
    ((rigidifiedRestrict X J a x (coefficientTest g)).obj (geometricFrame x F)).torsor ≅
      (geometricFrame x F).torsor :=
  (FppfTorsor.reindexComp J.toGrp ((parameterTests X a).map (coefficientTest g))
    (testCurveMap X a (t))).app F ≪≫
    eqToIso (congrArg (fun f : (parameterTests X a).obj (t) ⟶ Over.mk a.left =>
      (FppfTorsor.reindex J.toGrp f).obj F)
      (testCurveMap_natural X a (coefficientTest g)))

private theorem glue {S : Scheme.{u}} (G : GroupScheme S)
    [Smooth G.X.hom] [IsAffineHom G.X.hom] (Q : ModificationSquare S)
    (g : Q.K ⟶ G.X) : ∃ F : FppfTorsor G, FppfTorsor.IsModification Q.i Q.j g F := by
  have : IsOpenImmersion (𝟙 G : G ⟶ G).hom.hom.left :=
    inferInstanceAs (IsOpenImmersion (𝟙 G.X.left))
  exact (FppfTorsor.torsorModificationStatement S G G (𝟙 _)
    Q.U Q.D Q.K Q.i Q.j Q.overlap Q.excision g).1

variable {x} [Smooth J.X.hom] [IsAffineHom J.X.hom]
attribute [local instance] testAffine testSmooth
variable {D : BasedDatum.{v,w,u}} {Γ : Type*} [Group Γ] {m : Γ →* D.datum.Aut}
    (e : ComponentCoordinates (J := J) (a := a) m)
    {T P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C}
    {b : Spec (CommRingCat.of k) ⟶ T.left} {r : Spec (CommRingCat.of k) ⟶ P.left}
    (L : RegularTorusChart rs π P J D.X) (M : FramedModification X rs π P a x b r)
/-- The geometric marked class formula in the given cocharacter coordinates. -/
def MarkedCoordinates (x : Over.mk s ⟶ X) (b : Spec (CommRingCat.of k) ⟶ T.left)
    (r : Spec (CommRingCat.of k) ⟶ P.left) : Prop :=
  ComputesMarkedClasses (k := Ω) (s := (q) ≫ s) X D.datum L (testParameter X a (t))
    (testProjection (Over.mk s) (t) ≫ x) ((q) ≫ b) ((q) ≫ r)
    (cocharacterProjection (ρ := LocalDuality.cocharacterAction m) e)

variable (h : MarkedCoordinates e L x b r)
include h in
private theorem class_of_test
    (M' : FramedModification X rs π P (testParameter X a (t)) (testProjection (Over.mk s) (t) ≫ x)
      ((q) ≫ b) ((q) ≫ r)) (y : D.Y) (g' : M'.Q.K ⟶ (H).X) (F : Picard X J a)
    (hy : HasCocharacterValues X (testParameter X a (t)) (testProjection (Over.mk s) (t) ≫ x)
      ((q) ≫ b) ((q) ≫ r) D.datum L M' y g')
    (hf : FppfTorsor.IsModification M'.Q.i M'.Q.j g' (geometricFrame x F).torsor) :
    e (picardClass (Y) (H) (geometricFrame x F).torsor) = project m y := by
  unfold MarkedCoordinates at h
  have he := h M' y g' (geometricFrame x F).torsor hy hf
  exact (congrArg e he).trans (e.apply_symm_apply (project m y))

variable [IsSeparated X.hom]
include M h in
/-- Every cocharacter is realized over the ground field. Only the choice of
frame made afterwards uses the algebraic closure. -/
theorem marked_representative (y : D.Y) :
    ∃ (g : M.Q.K ⟶ (centralizer X J a).X) (F : Picard X J a),
      HasCocharacterValues X a x b r D.datum L M y g ∧
      FppfTorsor.IsModification M.Q.i M.Q.j g F ∧
      e (picardClass (Y) (H) (geometricFrame x F).torsor) = project m y := by
  obtain ⟨g, hg⟩ := M.exists_transitions D.datum L
  obtain ⟨M', g', hg', hmod⟩ := M.exists_test D.datum L (t) g hg
  let G := (centralizer X J a).toGrp
  have : Smooth G.X.hom := centralizer_smooth X J a
  have : IsAffineHom G.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom J.X.hom›
  obtain ⟨F, hF⟩ := glue G M.Q (g y)
  refine ⟨g y, F, hg y, hF, class_of_test e L h M' y (g' y) F (hg' y) ?_⟩
  exact (hmod y _).mp (isTestModification_reindex X J a (D := M.Q) (g := g y) (P := F) hF (t))

variable [Finite k]
include M h in
theorem stableGenerators_of_mark : StableGenerators (x := x) e := by
  refine ⟨Set.univ, Submodule.span_univ, fun y _ => ?_⟩
  obtain ⟨_, F, _, _, hF⟩ := marked_representative e L M h y
  exact ⟨geometricFrame x F, hF, ⟨geometricFrameIso x F _⟩⟩

variable [GeometricallyConnected (markedGroup X J a x).X.hom]
    (R : RigidifiedRepresentation X J a x)

/-- A degree-zero point obtained by modifying at the mark by a cocharacter
with the specified class. -/
def IsMarkedTwist (l : LinearMap.ker (degree m)) (z : geometricPoints k (degreePicard R m)) :
    Prop :=
  ∃ (y : D.Y) (g : M.Q.K ⟶ (centralizer X J a).X) (F : Picard X J a),
    project m y = l.val ∧ HasCocharacterValues X a x b r D.datum L M y g ∧
    FppfTorsor.IsModification M.Q.i M.Q.j g F ∧
    ComponentPower.points R.group (degreeOrder m) z = R.point (geometricFrame x F)

omit [Finite k] in
include h in
theorem exists_markedTwist (l : LinearMap.ker (degree m)) :
    ∃ z, IsMarkedTwist L M R l z := by
  obtain ⟨y,hy⟩ := project_surjective m l.val
  obtain ⟨g,F,hg,hF,he⟩ := marked_representative e L M h y
  have hz : R.point (geometricFrame x F) ∈ (ComponentPower.points R.group (degreeOrder m)).range := by
    rw [mem_degreeGroup R.group m (componentEquiv R e), componentEquiv_apply,
      picardCoordinate_point, he, hy]
    exact l.property
  obtain ⟨z,hz⟩ := hz
  exact ⟨z,y,g,F,hy,hg,hF,hz⟩

theorem twistIndex_of_markedTwist {l : LinearMap.ker (degree m)}
    {z : geometricPoints k (degreePicard R m)} (hz : IsMarkedTwist L M R l z) :
    (twistIndex R e (stableGenerators_of_mark e L M h)
      (Langlands.GroupTheory.twistClass
        (geometricFrobeniusOnPoints k (degreePicard R m).toGrp) z)).toAdd = l := by
  classical
  obtain ⟨y, g, F, hy, hg, hF, hz⟩ := hz
  obtain ⟨u, hu⟩ := M.exists_transitions D.datum L
  let v := Function.update u y g
  have hv : ∀ i, HasCocharacterValues X a x b r D.datum L M i (v i) := by
    intro i
    by_cases hi : i = y
    · subst i
      simpa only [v, Function.update_self] using hg
    · simpa only [v, Function.update_of_ne hi] using hu i
  obtain ⟨M', v', hv', hmod⟩ := M.exists_test D.datum L (t) v hv
  apply Subtype.ext
  rw [twistIndex_apply, hz, picardCoordinate_point, ← hy]
  refine class_of_test e L h M' y (v' y) F (hv' y) ((hmod y _).mp ?_)
  rw [show v y = g from Function.update_self ..]
  exact isTestModification_reindex X J a (D := M.Q) (g := g) (P := F) hF (t)

end PicardFibre
end Langlands.Endoscopy.Weighted
