import Langlands.Ngo.CameralRegularEvaluation
import Langlands.Ngo.CameralTwistedRoot
import Langlands.Ngo.CameralRootFrame

/-! # Transport of centralizer sections by a map of framed cameral covers -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.ToralTwist Langlands.Ngo.Cameral
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.GroupScheme.Loop

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
  {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {T U V : Over S} {c d : T ⟶ A.base.bundle}

/-- A morphism of the cameral covers in outer frames. Its source is the
cover of `d`. All test changes and the semidirect action are included. -/
structure CameralFrameMap (d c : T ⟶ A.base.bundle) where
  map {U : Over S} (g : U ⟶ T) {b b' : U ⟶ A.base.bundle} (hd : g ≫ d = b) (hc : g ≫ c = b') :
    Frame A (.id ρ) b → Frame A (.id ρ) b'
  naturality {U V : Over S} (g : U ⟶ T) {b b' : U ⟶ A.base.bundle}
    (hd : g ≫ d = b) (hc : g ≫ c = b') (p : Frame A (.id ρ) b) (l : V ⟶ U)
    {z z' : V ⟶ A.base.bundle} (hz : l ≫ b = z) (hz' : l ≫ b' = z') :
    map (l ≫ g) (by rw [Category.assoc, hd, hz]) (by rw [Category.assoc, hc, hz']) (p.restrict l hz) =
      (map g hd hc p).restrict l hz'
  move {U : Over S} (g : U ⟶ T) {b b' : U ⟶ A.base.bundle}
    (hd : g ≫ d = b) (hc : g ≫ c = b') (p : Frame A (.id ρ) b)
    (q : P.weylGroup ⋊[Langlands.Ngo.weylAction (a.comp (MonoidHom.id D))] D) : map g hd hc (p.move q) = (map g hd hc p).move q

namespace CameralFrameMap

variable (F : CameralFrameMap d c)

private theorem map_congr {l l' : U ⟶ T} (hl : l = l') {b b' : U ⟶ A.base.bundle}
    (h : l ≫ d = b) (h' : l ≫ c = b') (t : l' ≫ d = b) (t' : l' ≫ c = b')
    (p : Frame A (.id ρ) b) : F.map l h h' p = F.map l' t t' p := by
  subst l'
  rfl

/-- Restrict a map of framed covers to a new base. -/
def restrict (g : U ⟶ T) {b b' : U ⟶ A.base.bundle} (hd : g ≫ d = b) (hc : g ≫ c = b') :
    CameralFrameMap b b' where
  map l _ _ h h' := F.map (l ≫ g) (by rw [Category.assoc, hd, h]) (by rw [Category.assoc, hc, h'])
  naturality l _ _ h h' p m _ _ hz hz' := by
    have t := F.naturality (l ≫ g) ((Category.assoc _ _ _).trans ((congrArg (l ≫ ·) hd).trans h))
      ((Category.assoc _ _ _).trans ((congrArg (l ≫ ·) hc).trans h')) p m hz hz'
    exact (F.map_congr (Category.assoc m l g) _ _ _ _ _).trans t
  move l _ _ h h' p q := F.move (l ≫ g) _ _ p q

/-- Precomposition on families of character values. -/
def precomp : families A (.id ρ) c →* families A (.id ρ) d where
  toFun y := ⟨fun _ g p => y.val _ g (F.map g rfl rfl p), by
    constructor
    · intro U V g p l χ
      dsimp only
      rw [F.naturality g rfl rfl p l (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm]
      exact y.property.1 g _ l χ
    · intro U g p q χ
      dsimp only
      rw [F.move]
      exact y.property.2 g _ q χ⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem precomp_root {y : families A (.id ρ) c} (hy : y ∈ rootFamilies A (.id ρ) c) :
    F.precomp y ∈ rootFamilies A (.id ρ) d := by
  intro L _ _ r g p i hi
  apply hy L r g (F.map g rfl rfl p) i
  rw [← Frame.move_inl, ← F.move, Frame.move_inl, hi]

variable {M : GroupScheme A.base.bundle.left} {e : Evaluation A M} (he : e.IsRoot)

private theorem exists_pull (x : Over.mk c.left ⟶ M.X) (he : e.IsRoot) :
    ∃ y : Over.mk d.left ⟶ M.X, e.inFrames (.id ρ) d y = F.precomp (e.inFrames (.id ρ) c x) := by
  apply ExistsUnique.exists
  apply he.existsUnique
  apply F.precomp_root
  rw [← (he (.id ρ) c).2]
  exact ⟨x, rfl⟩

private def liftHom {L N O : Type*} [Monoid L] [Monoid N] [Monoid O]
    (u : L →* O) (v : N →* O) (hv : Function.Injective v) (h : ∀ l, ∃ n, v n = u l) : L →* N where
  toFun l := (h l).choose
  map_one' := hv (by rw [(h 1).choose_spec, map_one, map_one])
  map_mul' l m := hv (by rw [(h _).choose_spec, map_mul, map_mul, (h _).choose_spec,
    (h _).choose_spec])

/-- Pull back sections of any realization of the cameral root subgroup. -/
def pull : (Over.mk c.left ⟶ M.X) →* (Over.mk d.left ⟶ M.X) :=
  liftHom (F.precomp.comp (e.inFrames (.id ρ) c)) (e.inFrames (.id ρ) d)
    (he (.id ρ) d).1 (fun x => F.exists_pull x he)

theorem pull_spec (x : Over.mk c.left ⟶ M.X) :
    e.inFrames (.id ρ) d (F.pull he x) = F.precomp (e.inFrames (.id ρ) c x) :=
  (F.exists_pull x he).choose_spec

theorem eval_pull (x : Over.mk c.left ⟶ M.X) (g : U ⟶ T) {b b' : U ⟶ A.base.bundle}
    (hd : g ≫ d = b) (hc : g ≫ c = b') (p : Frame A (.id ρ) b) :
    e.eval p (overParameter g hd ≫ F.pull he x) =
      e.eval (F.map g hd hc p) (overParameter g hc ≫ x) := by
  subst b b'
  exact congrArg (fun y : families A (.id ρ) d => y.val _ g p) (F.pull_spec he x)

theorem pull_naturality (x : Over.mk c.left ⟶ M.X) (g : U ⟶ T) {b b' : U ⟶ A.base.bundle}
    (hd : g ≫ d = b) (hc : g ≫ c = b') :
    overParameter g hd ≫ F.pull he x = (F.restrict g hd hc).pull he (overParameter g hc ≫ x) := by
  apply (he (.id ρ) b).1
  apply Subtype.ext
  funext V l p
  have hd' : (l ≫ g) ≫ d = l ≫ b := by rw [Category.assoc, hd]
  have hc' : (l ≫ g) ≫ c = l ≫ b' := by rw [Category.assoc, hc]
  have h₁ : overParameter l (c := b) rfl ≫ overParameter g hd = overParameter (l ≫ g) hd' := by
    ext1; rfl
  have h₂ : overParameter l (c := b') rfl ≫ overParameter g hc = overParameter (l ≫ g) hc' := by
    ext1; rfl
  change e.eval p (overParameter l rfl ≫ overParameter g hd ≫ F.pull he x) =
    e.eval p (overParameter l rfl ≫ (F.restrict g hd hc).pull he (overParameter g hc ≫ x))
  rw [(F.restrict g hd hc).eval_pull he _ l rfl rfl p,
    ← Category.assoc, h₁, ← Category.assoc, h₂, F.eval_pull he x (l ≫ g) hd' hc' p]
  rfl

/-- The two covers agree on frames over a given test, including all its further tests. -/
def IdentityOver (g : U ⟶ T) (h : g ≫ d = g ≫ c) : Prop :=
  ∀ {V : Over S} (l : V ⟶ U) (p : Frame A (.id ρ) (l ≫ g ≫ c)),
    (F.restrict g h rfl).map l rfl rfl p = p

/-- Transport restricts to the original section wherever the map on frames is the identity. -/
theorem pull_eq_of_identity (x : Over.mk c.left ⟶ M.X) (g : U ⟶ T)
    (h : g ≫ d = g ≫ c) (hi : F.IdentityOver g h) :
    overParameter g h ≫ F.pull he x = overParameter g (c := c) rfl ≫ x := by
  rw [F.pull_naturality he x g h rfl]
  apply (he (.id ρ) _).1
  rw [pull_spec]
  apply Subtype.ext
  funext V l p
  exact congrArg (fun q => (e.inFrames (.id ρ) (g ≫ c) (overParameter g rfl ≫ x)).val V l q)
    (hi l p)

end CameralFrameMap
end Langlands.GroupScheme.Loop
