import Langlands.Ngo.CameralEndoscopy
import Langlands.Ngo.CameralRegularEvaluationProof
import Langlands.Ngo.CameralTorusProof

/-! # The comparison with the twisted fixed group and endoscopic transfer -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Ngo.ToralTwist
open scoped CategoryTheory.MonObj
universe u v w z t

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {I : Type v} [Finite I] {J : Type w} [Finite J]
    {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
    {G : RootDatum I X Y} {H : RootDatum J X Y} {h : IsRootSubdatum G H}
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
    {D E C : Type t} [Group D] [Group E] [Group C]
    {ρ : EtaleRightTorsor S D} {σ : EtaleRightTorsor S E} {Q : EtaleRightTorsor S C}
    {a : D →* G.Aut} {b : E →* H.Aut} {θ : C →* D} {φ : C →* E}
    {A : ToralTwist f ρ a} {B : ToralTwist f σ b}
    {δ : Q.ChangeOfGroup ρ θ} {τ : Q.ChangeOfGroup σ φ}
    {ν : B.base.bundle ⟶ A.base.bundle} {l : IsFramedTransfer h A B δ τ ν}
    {M : GroupScheme A.base.bundle.left} {N : GroupScheme B.base.bundle.left}
    {F : TwistedFixed A} {F' : TwistedFixed B}

private theorem map_points {V Z : Scheme.{u}} (c : Z ⟶ V) {U U' : GroupScheme V}
    (m : U ⟶ U') (T : Over Z) (y : T ⟶ ((baseChange c).obj U).X) :
    baseChangePointsEquiv c U' T (y ≫ ((baseChange c).map m).hom.hom) =
      baseChangePointsEquiv c U T y ≫ m.hom.hom :=
  (Over.mapPullbackAdj c).homEquiv_naturality_right_symm y m.hom.hom

namespace TwistedRoot

variable (R : TwistedRoot F) (d : M ≅ R.group.toGrp)

/-- Comparison with the fixed group via an identification with the root subgroup. -/
def toFixed : M ⟶ F.group.toGrp := d.hom ≫ R.incl

theorem toFixed_eval {T : Over S} {c : T ⟶ A.base.bundle}
    (p : Frame A (.id ρ) c) (y : Over.mk c.left ⟶ M.X) :
    F.evaluation.eval p (y ≫ (R.toFixed d).hom.hom) = (R.evaluation d).eval p y := by
  change F.evaluation.eval p (y ≫ d.hom.hom.hom ≫ R.incl.hom.hom) =
    F.evaluation.eval p ((y ≫ d.hom.hom.hom) ≫ R.incl.hom.hom)
  rw [Category.assoc]

theorem toFixed_open : IsOpenImmersion (R.toFixed d).hom.hom.left := by
  have := R.immersion
  have : IsIso d.hom.hom.hom.left :=
    inferInstanceAs (IsIso (((Grp.forget _) ⋙ Over.forget _).map d.hom))
  change IsOpenImmersion (d.hom.hom.hom.left ≫ R.incl.hom.hom.left)
  infer_instance

theorem toFixed_neutral : IdentifiesNeutral (R.toFixed d) := by
  have := F.smooth
  have := R.toFixed_open d
  exact identifiesNeutral_of_open _

/-- The comparison becomes an isomorphism on every regular semisimple parameter. -/
theorem toFixed_isIso [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y]
    [Module.Finite ℤ Y] [G.IsReduced] {bG : G.Base} (hg : GoodCharacteristic k bG)
    {Z : Scheme.{u}} {g : Z ⟶ S} (c : Over.mk g ⟶ A.base.bundle)
    (hc : c.left ⁻¹ᵁ A.regular = ⊤) : IsIso ((baseChange c.left).map (R.toFixed d)) := by
  obtain ⟨W⟩ := toralTwistWeyl f ρ a A
  obtain ⟨L⟩ := cameralTorus k G _ hg f ρ a A W g c hc
  have hW : W.SimplyTransitive := toralTwistTorsor k G _ hg f ρ a A W
  let P := pairTorsor W c hW hc (locally_frame_lift bG hg c hc)
  have hr := cameralRegularEvaluation k G _ hg f ρ a A _ _ (.inr (R.evaluation_isRoot d))
  have hf := cameralRegularEvaluation k G _ hg f ρ a A _ _ (.inl F.fixed)
  obtain ⟨i, hi, _⟩ := hr.2 W g c hc L
  obtain ⟨j, hj, _⟩ := hf.2 W g c hc L
  have eq : ((baseChange c.left).map (R.toFixed d)) ≫ j.hom = i.hom := by
    apply (Grp.forget _).map_injective
    apply TwistedGroup.hom_ext_frames P
    intro T p y
    let s := pairFrame (c := c) p
    let x := pairLift (c := c) p
    apply (L.eval s x).injective
    change L.eval s x (y ≫ ((baseChange c.left).map (R.toFixed d)).hom.hom ≫ j.hom.hom.hom) =
      L.eval s x (y ≫ i.hom.hom.hom)
    rw [← Category.assoc, hj, hi, map_points, R.toFixed_eval]
  rw [← isIso_comp_right_iff _ j.hom, eq]
  infer_instance

variable (R' : TwistedRoot F') (d' : N ≅ R'.group.toGrp)

/-- The transfer on the two root models is the restriction of the
transfer on their ambient fixed groups, also at singular parameters. -/
theorem toFixed_transfer (r : HasTransfer l (R.evaluation d) (R'.evaluation d'))
    (s : HasTransfer l F.evaluation F'.evaluation) :
    (baseChange ν.left).map (R.toFixed d) ≫ s.hom = r.hom ≫ R'.toFixed d' := by
  let P := ((baseChange ν.left).obj M).X
  let c : Over.mk (P.hom ≫ B.base.bundle.hom) ⟶ B.base.bundle := Over.homMk P.hom rfl
  apply Grp.hom_ext
  apply (F'.fixed τ c).1
  apply Subtype.ext
  funext U g p
  let y := overParameter g (rfl : g ≫ c = g ≫ c)
  change F'.evaluation.eval p.outer (y ≫ ((baseChange ν.left).map (R.toFixed d)).hom.hom ≫
    s.hom.hom.hom) = F'.evaluation.eval p.outer (y ≫ r.hom.hom.hom ≫ (R'.toFixed d').hom.hom)
  rw [← Category.assoc, s.matchesTransfer, map_points, R.toFixed_eval,
    ← Category.assoc, R'.toFixed_eval, r.matchesTransfer]

end TwistedRoot
end Langlands.Ngo.Cameral
