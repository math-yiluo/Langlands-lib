import Langlands.GroupScheme.Loop.CameralInvariant
import Langlands.GroupScheme.Loop.TwistedTautologicalLie
import Langlands.GroupScheme.Loop.AdicOrbit
import Langlands.Ngo.TwistedRegularOrbitProof

/-! # Transport into the Lie algebra of a second Kostant centralizer -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Cameral
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u v w z

namespace Langlands.GroupScheme.Loop

open Langlands.GroupScheme.Lie SectionTangent ActionStabilizer ToralTwist
open CategoryTheory.CartesianMonoidalCategory

/-- An ambient conjugator carrying the section at `c` into the Lie algebra of the
stabilizer at `d`, together with a tangent element witnessing this membership. -/
structure LieTransport {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
    (b : SchemeAction G Z) (ε : C ⟶ Z) (L : @LieChart S G Z b) (c d : T ⟶ C) where
  conjugator : T ⟶ G.X
  tangent : relativeKernel (fibreGroup b ε) (Over.mk d.left)
  image : differential (b := b) ε d tangent = L.points T (b.act conjugator (c ≫ ε))

namespace CameralFrameMap

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle} {T R : Over S}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)
  {E : Evaluation A K.centralizer}

private theorem affine_orbit [IsAffineHom B.bundle.X.hom] :
    IsAffineHom (sectionOrbit U.adjointAction K.pair.sectionMap).left := by
  let q := sectionOrbit U.adjointAction K.pair.sectionMap
  have := U.affine
  have : IsAffineHom (pullback.fst B.bundle.X.hom A.base.bundle.hom) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ A.affineBase
  have : IsAffineHom (q.left ≫ U.X.hom) := by
    rw [q.w]
    change IsAffineHom (pullback.fst B.bundle.X.hom A.base.bundle.hom ≫ B.bundle.X.hom)
    infer_instance
  exact IsAffineHom.of_comp q.left U.X.hom

variable {K} {R : Type u} [CommRing R] {r : Spec (CommRingCat.of R) ⟶ S}
  {c d : Over.mk r ⟶ A.base.bundle}

/-- The special test of the adic base, viewed over the same scheme. -/
abbrev special (r : Spec (CommRingCat.of R) ⟶ S) (J : Ideal R) :
    Over.mk (AdicOrbit.reduction J ≫ r) ⟶ Over.mk r := Over.homMk (AdicOrbit.reduction J) rfl

set_option maxHeartbeats 3000000 in
/-- Lift the identity on the special test to an integral conjugator of the transported vector. -/
theorem exists_lieTransport (F : CameralFrameMap d c) [IsAffineHom B.bundle.X.hom]
    [Surjective A.cover.left] [_root_.IsReduced R] (J : Ideal R) [IsAdicComplete J R]
    (hn : K.IsCameralEvaluation E) (hE : E.IsRoot) (hg : GoodCharacteristic k p.base)
    (hd : Dense {x : (Over.mk r).left | c.left x ∈ A.regular ∧ d.left x ∈ A.regular})
    (hs : ∀ {Z} (g : Z ⟶ Over.mk r) (q : Frame A (.id ρ) (g ≫ d)), (F.map g rfl rfl q).s = q.s)
    (h : special r J ≫ d = special r J ≫ c) (hi : F.IdentityOver (special r J) h) :
    ∃ t : LieTransport U.adjointAction K.pair.sectionMap (chart U) c d,
      AdicOrbit.reduction J ≫ t.conjugator.left =
        AdicOrbit.reduction J ≫ (1 : Over.mk r ⟶ B.bundle.X).left := by
  let : ModObj B.bundle.X U.X := U.adjointAction
  have : IsReduced (Over.mk r).left := inferInstanceAs (IsReduced (Spec (CommRingCat.of R)))
  have := U.affine
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have : Smooth (sectionOrbit U.adjointAction K.pair.sectionMap).left :=
    (twistedRegularOrbit hg K).2.1.smooth
  have := affine_orbit K
  have hχ : U.adjointAction.hom ≫ K.pair.characteristic = snd B.bundle.X U.X ≫ K.pair.characteristic := by
    have h' := K.adjoint (fst B.bundle.X U.X) (snd B.bundle.X U.X)
    rwa [SchemeAction.act, lift_fst_snd, Category.id_comp] at h'
  obtain ⟨j, hj⟩ := exists_lift (b := U.adjointAction) K.pair.sectionMap c (chart U)
    (LieChart.selfCentralizing_twist B (chart U))
  have ha := F.vector_invariant hn hE hg hd hs j hj
  have hy := F.vector_reduction (b := U.adjointAction) K.pair.sectionMap (chart U) hE j hj
    (special r J) h hi
  obtain ⟨g, hg', hg₀⟩ := AdicOrbit.exists_conjugator J U.adjointAction K.pair.characteristic
    K.pair.sectionMap hχ K.section_comp c _ ha (congrArg Over.Hom.left hy)
  refine ⟨⟨g, F.pullTangent hE j, ?_⟩, hg₀⟩
  rw [hg']
  exact (F.vector_points (b := U.adjointAction) K.pair.sectionMap (chart U) hE j).symm

end CameralFrameMap
end Langlands.GroupScheme.Loop
