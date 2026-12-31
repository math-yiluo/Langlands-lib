import Langlands.Endoscopy.Weighted.RegularFrameDisplacement
import Langlands.Endoscopy.Weighted.FrameCharacterBounds
import Langlands.Endoscopy.Weighted.MarkedTwistFrames
import Langlands.Ngo.Hitchin.PicardModel.FrameGeometric

/-! # Rigidity of an automorphism fixing one regular frame -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Langlands.GroupScheme Langlands.Endoscopy.Weighted.CurvePowerBounds
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.HiggsFiber
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- A schematically dense geometric curve point where the indicated group
is a torus. -/
def HasToricCurvePoint (k : Type u) [Field k] {F : Scheme.{u}} (H : GroupScheme F)
    (R : Over F) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra k L)
    (d : Spec (CommRingCat.of L) ⟶ R.left),
      Algebra.trdeg k L ≤ 1 ∧ IsSchemeTheoreticallyDominant d ∧ QuasiCompact d ∧
      IsTorus ((baseChange (d ≫ R.hom)).obj H)

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  {E : StabilizerEvaluation (G := G) b χ J.toGrp} (P : HiggsFiber X a χ h)
  {U : V.left.Opens} (he : E.IsRegularOn U) {rs : C.left.Opens} (hu : χ.left ⁻¹ᵁ rs ≤ U)
  {R : Over (family X S).left} (hi : Set.range (R.hom ≫ a.left) ⊆ rs)

local notation "H" => CommGroupScheme.toGrp (centralizer X J a)
local notation "F" => Comma.left (family X S)
local notation "A" => familyGroup X G S

include hu hi in
private theorem regularOnTest (T : Over R.left) (r : (Over.map R.hom).obj T ⟶ P.pair.bundle.X) :
    Set.range (P.fieldAt r).left ⊆ U := by
  rintro _ ⟨x, rfl⟩
  apply hu
  change χ.left ((P.fieldAt r).left x) ∈ rs
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← P.parameterAt_eq]
  exact hi ⟨T.hom x, rfl⟩

variable [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom G.X.hom]
  [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
  {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
  (t : (family X S).left ⟶ Spec (CommRingCat.of K)) [UniversallyClosed t]
  (ht : HasToricCurvePoint k (centralizer X J a).toGrp R)

omit [GeometricallyConnected G.X.hom] in
include he hu hi ht t in
private theorem displacement_eq_one {T : Over R.left} [Flat T.hom] [ConnectedSpace T.left]
    [Surjective T.hom] [LocallyOfFiniteType T.hom]
    (r : (Over.map R.hom).obj T ⟶ P.pair.bundle.X) (v : P.pair ⟶ P.pair)
    {W : Over F} [Nonempty W.left] (p : W ⟶ (Over.map R.hom).obj T)
    (hp : (p ≫ r) ≫ v.bundleMap.iso.hom = p ≫ r) :
    P.frameDisplacement he v r (P.regularOnTest hu hi T r) = 1 := by
  obtain ⟨L, hL, hc, ha, d, hd, hs, hq, ht⟩ := ht
  obtain ⟨f, hf⟩ := Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.exists_lift_of_surjective T.hom d
  let z : Over.mk d ⟶ T := Over.homMk f hf
  let w := (Over.map R.hom).map z
  let y := P.frameDisplacement he v r (P.regularOnTest hu hi T r)
  have hh : ∀ s : Over.mk (d ≫ R.hom) ⟶ P.pair.bundle.X,
      s ≫ P.bundleGauge v = P.evaluate E s (w ≫ y) :=
    fun s => P.bundleGauge_evaluate he v r (P.regularOnTest hu hi T r) w s
  obtain ⟨m, hm, hy⟩ := P.exists_gauge_exponent he (d ≫ R.hom) ht
    (P.regularOnTest hu hi (Over.mk d)) (P.bundleGauge v) (w ≫ y) hh hd t
  let ιk : k →+* Γ(F, ⊤) :=
    (t.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom).comp (algebraMap k K)
  have hm' : IsUnit (m : Γ(F, ⊤)) := by simpa only [map_natCast] using hm.map ιk
  have : IsAffineHom (H).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
  have : Smooth (H).X.hom := inferInstanceAs (Smooth (pullback.snd J.X.hom a.left))
  have : ConnectedSpace ((Over.map R.hom).obj T).left := inferInstanceAs (ConnectedSpace T.left)
  refine eq_one_of_marked_torsion H hm' y ?_ p (P.frameDisplacement_one he v r _ p hp)
  have hv : FrameInvariant R.hom y := P.frameDisplacement_invariant he v R.hom r _
  have : IsSchemeTheoreticallyDominant (Over.mk d).hom := hs
  have : QuasiCompact (Over.mk d).hom := hq
  refine eq_one_of_invariant H (y ^ m) ?_ z ?_
  · intro D f g
    rw [MonObj.comp_pow, MonObj.comp_pow, hv f g]
  · rw [MonObj.comp_pow]
    exact hy

include he hu hi ht t in
/-- On a universally closed family, a Higgs automorphism fixing a frame
above a nonempty marking is trivial under the toric curve test on a
connected, schematically dense regular locus. -/
theorem eq_id_of_fixed_frame [ConnectedSpace R.left]
    [IsSchemeTheoreticallyDominant R.hom] [QuasiCompact R.hom]
    {W : Over F} [Nonempty W.left] (l : W ⟶ R) (q : W ⟶ P.pair.bundle.X)
    (v : P.pair ⟶ P.pair) (hv : q ≫ v.bundleMap.iso.hom = q) : v = 𝟙 _ := by
  let Q := P.pair.bundle.X
  have : IsAffineHom (A).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (family X S).hom inferInstance
  have : GeometricallyConnected (A).X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd G.X.hom (family X S).hom))
  have : GeometricallyConnected Q.hom := FrameWeil.torsor_geometric P.pair.bundle
  have : IsAffineHom Q.hom := P.pair.bundle.affine
  have : Flat Q.hom := P.pair.bundle.flat
  have : LocallyOfFinitePresentation Q.hom := P.pair.bundle.lfp
  have : Surjective Q.hom := P.pair.bundle.surjective
  let T := Over.mk (pullback.snd Q.hom R.hom)
  let r : (Over.map R.hom).obj T ⟶ Q := Over.homMk (pullback.fst Q.hom R.hom) pullback.condition
  let p : W ⟶ (Over.map R.hom).obj T := Over.homMk
    (pullback.lift q.left l.left ((Over.w q).trans (Over.w l).symm)) (by
      rw [Over.map_obj_hom, ← Category.assoc, show T.hom = pullback.snd Q.hom R.hom from rfl,
        pullback.lift_snd, Over.w])
  have hp : p ≫ r = q := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have : ConnectedSpace T.left := inferInstanceAs (ConnectedSpace ↥(pullback Q.hom R.hom))
  have : Flat T.hom := inferInstanceAs (Flat (pullback.snd Q.hom R.hom))
  have : LocallyOfFiniteType T.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd Q.hom R.hom))
  have : Surjective T.hom := inferInstanceAs (Surjective (pullback.snd Q.hom R.hom))
  have hy := P.displacement_eq_one he hu hi t ht r v p (by rw [hp, hv])
  have heq := P.frameDisplacement_spec he v r (P.regularOnTest hu hi T r)
  rw [hy, map_one, one_smul] at heq
  apply HiggsPair.Hom.ext
  apply FppfTorsor.Hom.ext
  apply Iso.ext
  change v.bundleMap.iso.hom = 𝟙 Q
  refine SchematicHomEquality.over_hom_ext _ _ (pullback.fst Q.hom R.hom) ?_
  rw [Over.id_left, Category.comp_id]
  exact congrArg CommaMorphism.left heq.symm

include he hu hi ht t in
/-- The groupoid of Higgs objects with a frame of prescribed field
over the marking has at most one arrow between any two objects. -/
theorem fieldFrames_thin [ConnectedSpace R.left]
    [IsSchemeTheoreticallyDominant R.hom] [QuasiCompact R.hom]
    {W : Over F} [Nonempty W.left] (l : W ⟶ R) (z : W ⟶ fieldSpace a χ h)
    (x y : (fieldFrames (h := h) z).Elements) : Subsingleton (x ⟶ y) := by
  have htriv (u : x ⟶ x) : u = 𝟙 x := by
    apply Functor.Elements.hom_ext
    apply InducedCategory.hom_ext
    exact x.obj.eq_id_of_fixed_frame he hu hi t ht l x.val.val u.hom.hom
      (congrArg Subtype.val u.map_val)
  constructor
  intro f g
  have eq := congrArg (· ≫ g) (htriv (f ≫ inv g))
  simpa using eq

end Langlands.Ngo.Hitchin.HiggsFiber
