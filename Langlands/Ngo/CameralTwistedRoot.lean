import Langlands.Ngo.CameralTwistedFixed
import Langlands.Ngo.CameralNeutral

/-! # The root subgroup of a twisted fixed group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo
namespace Cameral

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E : Type v} [Group D] [Group E] {ρ : EtaleRightTorsor S D} {Q : EtaleRightTorsor S E}
  {a : D →* P.Aut} {θ : E →* D} (A : ToralTwist f ρ a)
  {T U V : Over S}
  {M N : GroupScheme A.base.bundle.left}

variable {A}

/-- Evaluate through a homomorphism of group schemes. -/
def Evaluation.precomp (e : Evaluation A M) (j : N ⟶ M) : Evaluation A N where
  eval p :=
    { toFun := fun y => e.eval p (y ≫ j.hom.hom)
      map_one' := by rw [MonObj.one_comp, map_one]
      map_mul' y z := by rw [MonObj.mul_comp, map_mul] }
  naturality g h p y χ := by
    change e.eval _ ((_ ≫ _) ≫ _) _ = _
    rw [Category.assoc]
    exact e.naturality g h p (y ≫ j.hom.hom) χ
  move p q y χ := e.move p q (y ≫ j.hom.hom) χ

theorem Evaluation.inFrames_precomp (e : Evaluation A M) (j : N ⟶ M)
    (δ : Q.ChangeOfGroup ρ θ) (c : T ⟶ A.base.bundle) (y : Over.mk c.left ⟶ N.X) :
    (e.precomp j).inFrames δ c y = e.inFrames δ c (y ≫ j.hom.hom) := by
  apply Subtype.ext
  funext U g p
  exact congrArg (e.eval p.outer) (Category.assoc (overParameter g rfl) y j.hom.hom)

/-- For a root realization each family satisfying the root condition lifts uniquely. -/
theorem Evaluation.IsRoot.existsUnique {e : Evaluation A M} (he : e.IsRoot)
    (δ : Q.ChangeOfGroup ρ θ) (c : T ⟶ A.base.bundle) (y : families A δ c)
    (hy : y ∈ rootFamilies A δ c) :
    ∃! z : Over.mk c.left ⟶ M.X, e.inFrames δ c z = y := by
  rw [← (he δ c).2] at hy
  obtain ⟨z, hz⟩ := hy
  exact ⟨z, hz, fun w hw => (he δ c).1 (hw.trans hz.symm)⟩

/-- A relatively affine open subgroup whose image is exactly the root
subfunctor in every system of frames. -/
structure TwistedRoot (F : TwistedFixed A) where
  group : CommGroupScheme A.base.bundle.left
  incl : group.toGrp ⟶ F.group.toGrp
  affine : IsAffineHom group.X.hom
  immersion : IsOpenImmersion incl.hom.hom.left
  root : (F.evaluation.precomp incl).IsRoot

namespace TwistedRoot

variable {F : TwistedFixed A} (R : TwistedRoot F)

theorem smooth : Smooth R.group.X.hom := by
  have := F.smooth
  have := R.immersion
  rw [← Over.w R.incl.hom.hom]
  infer_instance

theorem identifiesNeutral : IdentifiesNeutral R.incl := by
  have := F.smooth
  have := R.immersion
  exact identifiesNeutral_of_open R.incl

/-- A fixed section lifts to the open subgroup exactly when its evaluations
satisfy the root condition. -/
theorem lift_iff (δ : Q.ChangeOfGroup ρ θ) (c : T ⟶ A.base.bundle)
    (x : Over.mk c.left ⟶ F.group.X) :
    (∃! y : Over.mk c.left ⟶ R.group.X, y ≫ R.incl.hom.hom = x) ↔
      F.evaluation.inFrames δ c x ∈ rootFamilies A δ c := by
  constructor
  · rintro ⟨y, rfl, _⟩
    rw [← Evaluation.inFrames_precomp, ← (R.root δ c).2]
    exact ⟨y, rfl⟩
  · intro hx
    obtain ⟨y, hy, huniq⟩ := Evaluation.IsRoot.existsUnique R.root δ c _ hx
    rw [Evaluation.inFrames_precomp] at hy
    refine ⟨y, (F.fixed δ c).1 hy, fun z hz => huniq z ?_⟩
    dsimp only at hz ⊢
    rw [Evaluation.inFrames_precomp, hz]

end TwistedRoot
end Cameral

/-- The twisted geometric root condition is represented by a relatively
affine open subgroup of every model of the twisted fixed functor. -/
def CameralTwistedRootStatement : Prop :=
  ∀ (k : Type u) [Field k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum I X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → ∀ {S : Scheme.{u}} (f : S ⟶ Spec (CommRingCat.of k))
      {D : Type v} [Group D] (ρ : EtaleRightTorsor S D) (a : D →* P.Aut) (A : ToralTwist f ρ a)
      (F : Cameral.TwistedFixed A), Nonempty (Cameral.TwistedRoot F)

end Langlands.Ngo
