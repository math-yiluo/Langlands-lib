import Langlands.Endoscopy.Weighted.GenericFrameEvaluation
import Langlands.Endoscopy.Weighted.ValuationFrameBounds
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof
import Langlands.GroupScheme.IntegralTorsorPoint

/-! # Bounded characters from a Higgs gauge -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Weighted.CurvePowerBounds

variable {L : Type u} [Field L] {T : GroupScheme (Spec (CommRingCat.of L))}
  {I : Type u} [Finite I] (e : T ≅ splitTorus _ I)

local notation "D" => Spec (CommRingCat.of L)

/-- Field-valued coordinates in a splitting of the torus. -/
def torusCoordinates : (Over.mk (𝟙 D) ⟶ T.X) ≃* (I → Lˣ) :=
  (isoPointsEquiv e _).trans (splitTorus.affinePointsEquiv I (𝟙 D))

/-- Each coordinate is the value of a regular function on the torus. -/
theorem coordinate_regular (i : I) :
    ∃ a : Γ(T.X.left, ⊤), ∀ z : Over.mk (𝟙 D) ⟶ T.X,
      valueAt z.left a = (torusCoordinates e z i : L) := by
  refine ⟨(splitTorus.pointsEquiv I T.X e.hom.hom.hom i).val, fun z => ?_⟩
  have hz := congrFun (splitTorus.pointsEquiv_naturality I z e.hom.hom.hom) i
  exact congrArg (fun q => (Scheme.ΓSpecIso (.of L)).hom (Units.val q)) hz.symm

end Langlands.Endoscopy.Weighted.CurvePowerBounds

namespace Langlands.Ngo.Hitchin.HiggsFiber
open Langlands.Endoscopy.Weighted.CurvePowerBounds
open scoped HiggsPair

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  {E : StabilizerEvaluation (G := G) b χ J.toGrp} (P : HiggsFiber X a χ h)
  [IsAffineHom J.X.hom] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {L : Type u} [Field L] {U : V.left.Opens} (he : E.IsRegularOn U)

local notation "H" => CommGroupScheme.toGrp (centralizer X J a)
local notation "A" => familyGroup X G S
local notation "D" => Spec (CommRingCat.of L)
local notation "F" => Comma.left (family X S)

variable (x : Spec (CommRingCat.of L) ⟶ (family X S).left)
  (ht : IsTorus ((baseChange x).obj (centralizer X J a).toGrp))
  (hr : ∀ r : Over.mk x ⟶ P.pair.bundle.X, Set.range (P.fieldAt r).left ⊆ U)
  (g : P.pair.bundle.X ⟶ (familyGroup X G S).X) (j : Over.mk x ⟶ (centralizer X J a).X)
  (hj : ∀ r : Over.mk x ⟶ P.pair.bundle.X, r ≫ g = P.evaluate E r j)

include he ht hr hj in
/-- The powers of the centralizer point are realized in every frame by powers
of the global gauge. -/
theorem frameRealization_pow :
    FrameRealization P.pair.bundle.X.hom x (pullback.fst (A).X.hom x)
      (pullback.snd (A).X.hom x) (J := ((baseChange x).obj H).X.left)
      (fun n => ((baseChangeBasePointsEquiv x H).symm (j ^ n)).left) (fun n => (g ^ n).left) := by
  intro w hw
  let r : Over.mk x ⟶ P.pair.bundle.X := Over.homMk w hw
  let i := (P.frameEvaluation E r).hom.hom
  refine ⟨i.left, P.frameEvaluation_closed he x r (hr r) ht, ?_, ?_⟩
  · intro n
    let z := (baseChangeBasePointsEquiv x H).symm (j ^ n)
    rw [← Category.assoc]
    exact Over.w (z ≫ i)
  · intro n
    have hn : r ≫ g ^ n = P.evaluate E r (j ^ n) := by rw [MonObj.comp_pow, hj, map_pow]
    rw [P.frameEvaluation_fst, MulEquiv.apply_symm_apply, ← hn]
    rfl

include he ht hr hj in
/-- Over a geometric curve field, a centralizer point giving the same global
Higgs gauge in every frame has order prime to the characteristic. -/
theorem exists_gauge_exponent [Smooth G.X.hom] [IsAlgClosed L]
    {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    [Algebra k L] (hd : Algebra.trdeg k L ≤ 1)
    (t : F ⟶ Spec (CommRingCat.of K)) [UniversallyClosed t] :
    ∃ m : ℕ, IsUnit (m : k) ∧ j ^ m = 1 := by
  obtain ⟨I, hI, ⟨e⟩⟩ := ht.isRelativeTorus.isSplitTorus_of_isAlgClosed
  let coords := (baseChangeBasePointsEquiv x H).symm.trans (torusCoordinates e)
  refine exists_exponent coords.toMonoidHom coords.injective ?_ hd
  intro i
  obtain ⟨d, hd'⟩ := coordinate_regular e i
  have : Smooth (A).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom (family X S).hom))
  have : IsAffineHom (A).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ inferInstance
  have := P.pair.bundle.affine
  have := P.pair.bundle.surjective
  have : Smooth P.pair.bundle.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul A P.pair.bundle.X
    P.pair.bundle.flat P.pair.bundle.surjective inferInstance P.pair.bundle.isIso_leftSMul
  have hpb : IsPullback (pullback.fst (A).X.hom x) (pullback.snd (A).X.hom x) (A).X.hom
      (x ≫ 𝟙 F) := by rw [Category.comp_id]; exact .of_hasPullback _ _
  refine BoundedPowers.of_frames k t P.pair.bundle.X.hom (𝟙 F) hpb
    (fun n => ((baseChangeBasePointsEquiv x H).symm (j ^ n)).left) d ?_
    (fun n => (g ^ n).left) ?_ (P.frameRealization_pow he x ht hr g j hj)
  · intro n
    rw [hd']
    change (coords (j ^ n) i : L) = (coords j i : L) ^ n
    rw [map_pow, Pi.pow_apply, Units.val_pow_eq_pow_val]
  · intro n
    rw [Over.w, Category.comp_id]

end Langlands.Ngo.Hitchin.HiggsFiber
