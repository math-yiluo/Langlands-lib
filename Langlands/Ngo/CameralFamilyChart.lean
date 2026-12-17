import Langlands.Ngo.CameralFamily
import Langlands.Ngo.CameralTorusDescent
import Langlands.Ngo.AffineTwistProof

/-! # Equivariant families from the coordinates in a single frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.GroupScheme.RelativeMultiplicativeType
open Langlands.Ngo.ToralTwist
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E : Type v} [Group D] {ρ : EtaleRightTorsor S D} [Group E] {Q : EtaleRightTorsor S E}
  {a : D →* P.Aut} {θ : E →* D} {A : ToralTwist f ρ a}
  {δ : Q.ChangeOfGroup ρ θ} {T U V : Over S} {c : T ⟶ A.base.bundle}

abbrev TorusValue (X : Type u) [AddCommGroup X] (T : Over S) :=
  Multiplicative X →* (Γ(T.left, ⊤))ˣ

def torusRes (h : V ⟶ U) (y : TorusValue X U) : TorusValue X V :=
  (Units.map h.left.appTop.hom.toMonoidHom).comp y

abbrev subFrame (g : U ⟶ T) (p : Frame A δ (g ≫ c)) (h : V ⟶ U) :
    Frame A δ ((h ≫ g) ≫ c) := p.restrict h (Category.assoc h g c).symm

theorem frame_map (s : Q.F.obj (op T)) (g : U ⟶ T) (h : V ⟶ U) :
    Q.F.map (h ≫ g).op s = Q.F.map h.op (Q.F.map g.op s) := by
  rw [op_comp, Functor.map_comp]; rfl

theorem subFrame_s {s : Q.F.obj (op T)} {g : U ⟶ T} {p : Frame A δ (g ≫ c)}
    (hp : p.s = Q.F.map g.op s) (h : V ⟶ U) :
    (subFrame g p h).s = Q.F.map (h ≫ g).op s := by
  change Q.F.map h.op p.s = _
  rw [hp, frame_map]

omit [Group E] in
private theorem const_ext (d : LocallyConstant U.left E) {y z : TorusValue X U}
    (hc : ∀ {V : Over S} (h : V ⟶ U) (e : E), d.comap h.left.base.hom =
      LocallyConstant.const V.left e → torusRes h y = torusRes h z) : y = z := by
  obtain ⟨y, rfl⟩ := (pointsEquiv S X U).surjective y
  obtain ⟨z, rfl⟩ := (pointsEquiv S X U).surjective z
  apply congrArg (pointsEquiv S X U)
  ext1
  apply Scheme.hom_ext_of_forall
  intro t
  let W : U.left.Opens := ⟨{w | d w = d t}, d.isLocallyConstant.isOpen_fiber (d t)⟩
  refine ⟨W, show d t = d t from rfl, ?_⟩
  let h : Over.mk (W.ι ≫ U.hom) ⟶ U := Over.homMk W.ι rfl
  have he : h ≫ y = h ≫ z := by
    apply (pointsEquiv S X _).injective
    apply MonoidHom.ext
    intro χ
    change pointsEquiv S X _ (h ≫ y) (.ofAdd χ.toAdd) = pointsEquiv S X _ (h ≫ z) (.ofAdd χ.toAdd)
    rw [pointsEquiv_naturality, pointsEquiv_naturality]
    exact DFunLike.congr_fun (hc h (d t) (by ext w; exact w.property)) χ
  exact congrArg CommaMorphism.left he

namespace FamilyChart

variable (s : Q.F.obj (op T))

/-- Coordinates only at the restrictions of the chosen section. -/
structure Data (A : ToralTwist f ρ a) (δ : Q.ChangeOfGroup ρ θ) (c : T ⟶ A.base.bundle)
    (s : Q.F.obj (op T)) where
  value {U : Over S} (g : U ⟶ T) (p : Frame A δ (g ≫ c)) : p.s = Q.F.map g.op s → TorusValue X U
  nat {U V : Over S} (g : U ⟶ T) (p : Frame A δ (g ≫ c)) (hp : p.s = Q.F.map g.op s)
      (h : V ⟶ U) : value (h ≫ g) (subFrame g p h) (subFrame_s hp h) = torusRes h (value g p hp)
  weyl {U : Over S} (g : U ⟶ T) (p : Frame A δ (g ≫ c)) (hp : p.s = Q.F.map g.op s)
      (w : P.weylGroup) (χ : X) : value g (p.weyl w) hp (.ofAdd χ) =
        value g p hp (.ofAdd (w.val.weightEquiv χ))

def read (y : families A δ c) : Data A δ c s where
  value g p _ := y.val _ g p
  nat g p _ h := MonoidHom.ext fun χ => y.property.1 g p h χ.toAdd
  weyl g p _ w χ := by
    have hw := y.property.2 g p ⟨w, 1⟩ χ
    have he : p.move ⟨w, 1⟩ = p.weyl w := by
      apply Frame.ext
      · exact Q.act_one p.s
      · rw [Frame.move_x, weylLift_apply]
        simp only [map_one, mul_one]
        rfl
    rw [he, weylLift_apply] at hw
    simpa only [map_one, mul_one] using hw

private def norm (s : Q.F.obj (op T)) (g : U ⟶ T) (p : Frame A δ (g ≫ c)) : Frame A δ (g ≫ c) where
  s := Q.F.map g.op s
  x := (A.space.chart (δ.map.app _ (Q.F.map g.op s))).symm p.lift
  covers := by
    rw [← A.cover_chart, Equiv.apply_symm_apply, Frame.lift_cover]

private theorem norm_eq (g : U ⟶ T) (p : Frame A δ (g ≫ c)) (hp : p.s = Q.F.map g.op s) :
    norm s g p = p := by
  apply Frame.ext hp.symm
  change (A.space.chart _).symm p.lift = _
  rw [← hp]
  exact Equiv.symm_apply_apply _ _

private theorem norm_sub (g : U ⟶ T) (p : Frame A δ (g ≫ c)) (h : V ⟶ U) :
    norm s (h ≫ g) (subFrame g p h) = subFrame g (norm s g p) h := by
  apply Frame.ext (frame_map s g h)
  change (A.space.chart _).symm (p.restrict h _).lift = h ≫ (A.space.chart _).symm p.lift
  rw [Frame.restrict_lift, frame_map, NatTrans.naturality_apply δ.map]
  rw [Equiv.symm_apply_eq]
  rw [A.space.naturality, Equiv.apply_symm_apply]

variable {s} (d : Data A δ c s) (J : TwistedGroup Q (torusAction S (a.comp θ)))

theorem Data.congr {g : U ⟶ T} {p p' : Frame A δ (g ≫ c)} {hp : p.s = Q.F.map g.op s}
    {hp' : p'.s = Q.F.map g.op s} (h : p = p') : d.value g p hp = d.value g p' hp' := by
  subst p'; rfl

private def extend (g : U ⟶ T) (p : Frame A δ (g ≫ c)) : TorusValue X U :=
  TorusDescent.eval J p.s ((TorusDescent.eval J (Q.F.map g.op s)).symm
    (d.value g (norm s g p) rfl))

private theorem extend_nat (g : U ⟶ T) (p : Frame A δ (g ≫ c)) (h : V ⟶ U) :
    extend d J (h ≫ g) (subFrame g p h) = torusRes h (extend d J g p) := by
  let y := (TorusDescent.eval J (Q.F.map g.op s)).symm (d.value g (norm s g p) rfl)
  have hy : TorusDescent.eval J (Q.F.map (h ≫ g).op s) (h ≫ y) =
      d.value (h ≫ g) (norm s (h ≫ g) (subFrame g p h)) rfl := by
    have hh := d.nat g (norm s g p) rfl h
    rw [(d.congr (hp' := subFrame_s (p := norm s g p) (s := s) rfl h) (norm_sub s g p h)), hh, frame_map]
    apply MonoidHom.ext
    intro χ
    refine (TorusDescent.naturality J h _ y χ.toAdd).trans ?_
    dsimp only [y]
    rw [MulEquiv.apply_symm_apply]
    rfl
  unfold extend
  rw [← hy, MulEquiv.symm_apply_apply]
  exact MonoidHom.ext fun χ => TorusDescent.naturality J h p.s y χ.toAdd

private theorem extend_move (g : U ⟶ T) (p : Frame A δ (g ≫ c)) (hp : p.s = Q.F.map g.op s)
    (q : P.weylGroup ⋊[weylAction (a.comp θ)] E) (χ : X) :
    extend d J g (p.move q) (.ofAdd χ) =
      d.value g p hp (.ofAdd ((weylLift (a.comp θ) q).weightEquiv χ)) := by
  have he : norm s g (p.move q) = p.weyl q.left := by
    rw [← norm_eq s g (p.weyl q.left) hp]
    refine Frame.ext rfl ?_
    change (A.space.chart _).symm (p.weyl q.left |>.change q.right).lift = _
    rw [Frame.change_lift]; rfl
  unfold extend
  rw [d.congr (p' := p.weyl q.left) (hp' := hp) he]
  change TorusDescent.eval J (Q.act p.s (LocallyConstant.const U.left q.right)) _ _ = _
  rw [hp, TorusDescent.changeFrame, MulEquiv.apply_symm_apply, d.weyl]
  rfl

private theorem on_moves {y z : Values A δ c}
    (ny : ∀ {U V : Over S} (g : U ⟶ T) (p : Frame A δ (g ≫ c)) (h : V ⟶ U),
      y _ (h ≫ g) (subFrame g p h) = torusRes h (y _ g p))
    (nz : ∀ {U V : Over S} (g : U ⟶ T) (p : Frame A δ (g ≫ c)) (h : V ⟶ U),
      z _ (h ≫ g) (subFrame g p h) = torusRes h (z _ g p))
    (s : Q.F.obj (op T))
    (he : ∀ {U : Over S} (g : U ⟶ T) (p : Frame A δ (g ≫ c)), p.s = Q.F.map g.op s →
      ∀ q, y _ g (p.move q) = z _ g (p.move q)) : y = z := by
  funext U g p
  obtain ⟨r, hr, -⟩ := Q.simply_transitive (Q.F.map g.op s) p.s
  apply const_ext (U := U) r
  intro V h e hh
  rw [← ny, ← nz]
  let q : P.weylGroup ⋊[weylAction (a.comp θ)] E := ⟨1, e⟩
  let b := subFrame g p h
  have hb : b.s = Q.act (Q.F.map (h ≫ g).op s) (LocallyConstant.const V.left e) := by
    change Q.F.map h.op p.s = _
    rw [← hr, Q.restrict_act, hh, frame_map]
  have hm : (b.move q⁻¹).s = Q.F.map (h ≫ g).op s := by
    change Q.act b.s (LocallyConstant.const V.left e⁻¹) = _
    rw [hb, Q.act_mul, show LocallyConstant.const V.left e * LocallyConstant.const V.left e⁻¹ = 1 by ext; simp, Q.act_one]
  have H := he (h ≫ g) (b.move q⁻¹) hm q
  rw [Frame.move_mul, inv_mul_cancel, Frame.move_one] at H
  exact H

set_option maxHeartbeats 200000 in
private theorem all_move {U : Over S} (g : U ⟶ T) (p : Frame A δ (g ≫ c))
    (q : P.weylGroup ⋊[weylAction (a.comp θ)] E) (χ : X) :
    extend d J g (p.move q) (.ofAdd χ) =
      extend d J g p (.ofAdd ((weylLift (a.comp θ) q).weightEquiv χ)) := by
  let y : Values A δ c := fun _ g p => extend d J g (p.move q)
  let l : Multiplicative X →* Multiplicative X :=
    (weylLift (a.comp θ) q).weightEquiv.toAddEquiv.toAddMonoidHom.toMultiplicative
  let z : Values A δ c := fun _ g p => (extend d J g p).comp l
  change y U g p (.ofAdd χ) = z U g p (.ofAdd χ)
  suffices y = z by rw [this]
  refine on_moves (y := y) (z := z) ?_ ?_ s ?_
  · intro U V g p h
    exact (congrArg (extend d J (h ≫ g)) (Frame.restrict_move p h (Category.assoc h g c).symm q).symm).trans
      (extend_nat d J g (p.move q) h)
  · intro U V g p h
    dsimp only [z]
    rw [extend_nat]; rfl
  · intro U g p hp r
    apply MonoidHom.ext
    intro l
    change extend d J g ((p.move r).move q) (.ofAdd l.toAdd) =
      extend d J g (p.move r) (.ofAdd ((weylLift (a.comp θ) q).weightEquiv l.toAdd))
    rw [Frame.move_mul, extend_move d J g p hp, extend_move d J g p hp, map_mul]
    rfl

private def build (d : Data A δ c s) (J : TwistedGroup Q (torusAction S (a.comp θ))) :
    families A δ c := by
  refine ⟨fun _ g p => extend d J g p, ?_, ?_⟩
  · intro U V g p h χ
    exact DFunLike.congr_fun (extend_nat d J g p h) (Multiplicative.ofAdd χ)
  · intro U g p q χ
    exact all_move d J g p q χ

/-- Coordinates on tests with the restricted frame determine a unique family. -/
theorem existsUnique (d : Data A δ c s) : ∃! y : families A δ c,
    ∀ {U : Over S} (g : U ⟶ T) (p : Frame A δ (g ≫ c)) (hp : p.s = Q.F.map g.op s),
      y.val _ g p = d.value g p hp := by
  let := isAffineHom_diagonalizable S X
  obtain ⟨J, -⟩ := TwistedGroup.exists_of_descent affineTwist twistMap groupTwist Q
    (torusAction S (a.comp θ))
  refine ⟨build d J, ?_, ?_⟩
  · intro U g p hp
    change extend d J g p = _
    unfold extend
    rw [d.congr (hp' := hp) (norm_eq s g p hp), hp, MulEquiv.apply_symm_apply]
  · intro y hy
    apply Subtype.ext
    refine on_moves (fun g p h => MonoidHom.ext fun χ => y.property.1 g p h χ.toAdd)
      (fun g p h => extend_nat d J g p h) s ?_
    intro U g p hp q
    apply MonoidHom.ext
    intro χ
    refine (y.property.2 g p q χ.toAdd).trans ?_
    rw [hy g p hp]
    exact (extend_move d J g p hp q χ.toAdd).symm

end FamilyChart
end Langlands.Ngo.Cameral
