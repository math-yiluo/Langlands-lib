import Langlands.GroupScheme.Loop.CosetMap
import Langlands.GroupScheme.Dynamic.Uniqueness
import Langlands.GroupScheme.SchemeAction
import Langlands.GroupScheme.TorsorTwistMap

/-! # Integral actions on framed torsors -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}

instance discGroup_affine [IsAffineHom G.X.hom] : IsAffineHom (discGroup G A).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (discSpec A).hom)
  set_option backward.isDefEq.respectTransparency false in
    exact MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom G.X.hom)

namespace Framed

/-- Flat parameters are allowed when testing on the puncture. -/
theorem ext_on_puncture {X Y : Over (discSpec A).left} [Flat X.hom] [IsSeparated Y.hom]
    {f g : X ⟶ Y}
    (h : ∀ {W : Over (discSpec A).left} (_ : W ⟶ Over.mk (puncture A).left)
        (p : W ⟶ X), p ≫ f = p ≫ g) : f = g := by
  let j := (puncture A).left
  have : IsSchemeTheoreticallyDominant j :=
    isSchemeTheoreticallyDominant_specMap
      (φ := CommRingCat.ofHom (algebraMap (PowerSeries A) (LaurentSeries A)))
      HahnSeries.ofPowerSeries_injective
  have : QuasiCompact j := inferInstanceAs (QuasiCompact
    (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries A) (LaurentSeries A)))))
  apply Over.OverMorphism.ext
  refine ext_of_isSchemeTheoreticallyDominant Y.hom (by rw [Over.w, Over.w])
    (pullback.snd j X.hom) ?_
  let W : Over (discSpec A).left := Over.mk (pullback.snd j X.hom ≫ X.hom)
  let t : W ⟶ Over.mk j := Over.homMk (pullback.fst j X.hom) pullback.condition
  let p : W ⟶ X := Over.homMk (pullback.snd j X.hom) rfl
  exact congrArg (fun u : W ⟶ Y => u.left) (h t p)

/-- Two natural equivariant rules with a flat parameter agree if they agree at
the frame after every base change of the puncture. -/
theorem ext_with_parameter (x : Framed G A) {B Y : Over (discSpec A).left}
    [Flat B.hom] [IsSeparated Y.hom] [ModObj (discGroup G A).X Y]
    (a b : ∀ {W : Over (discSpec A).left}, (W ⟶ B) → (W ⟶ x.P.X) → (W ⟶ Y))
    (ha : ∀ {W Z : Over (discSpec A).left} (u : W ⟶ Z) (h : Z ⟶ B) (p : Z ⟶ x.P.X),
      u ≫ a h p = a (u ≫ h) (u ≫ p))
    (hb : ∀ {W Z : Over (discSpec A).left} (u : W ⟶ Z) (h : Z ⟶ B) (p : Z ⟶ x.P.X),
      u ≫ b h p = b (u ≫ h) (u ≫ p))
    (ea : ∀ {W : Over (discSpec A).left} (h : W ⟶ B) (g : W ⟶ (discGroup G A).X)
      (p : W ⟶ x.P.X), a h (g • p) = g • a h p)
    (eb : ∀ {W : Over (discSpec A).left} (h : W ⟶ B) (g : W ⟶ (discGroup G A).X)
      (p : W ⟶ x.P.X), b h (g • p) = g • b h p)
    (e : ∀ {W : Over (discSpec A).left} (h : W ⟶ B) (t : W ⟶ Over.mk (puncture A).left),
      a h (t ≫ x.frame) = b h (t ≫ x.frame))
    {W : Over (discSpec A).left} (h : W ⟶ B) (p : W ⟶ x.P.X) : a h p = b h p := by
  have : Flat x.P.X.hom := x.P.flat
  have : Flat (B ⊗ x.P.X).hom :=
    inferInstanceAs (Flat (pullback.fst B.hom x.P.X.hom ≫ B.hom))
  have eq : a (fst B x.P.X) (snd B x.P.X) = b (fst B x.P.X) (snd B x.P.X) := by
    apply ext_on_puncture
    intro Z t q
    rw [ha, hb]
    obtain ⟨g, hg, -⟩ := x.P.simplyTransitive (t ≫ x.frame) (q ≫ snd B x.P.X)
    rw [← hg, ea, eb, e]
  simpa only [ha, hb, lift_fst, lift_snd] using
    congrArg (fun u => lift h p ≫ u) eq

/-- An extension of the action in frame coordinates to the whole torsor.
Inversion in the formula is for the diagonal quotient convention of `IsTwist`. -/
structure IntegralAction (θ : J ⟶ G) (x : Framed G A) where
  action : SchemeAction (discGroup J A) x.P.X
  commute : ∀ {W : Over (discSpec A).left} (h : W ⟶ (discGroup J A).X)
    (g : W ⟶ (discGroup G A).X) (p : W ⟶ x.P.X),
    action.act h (g • p) = g • action.act h p
  frame : ∀ {W : Over (discSpec A).left} (h : W ⟶ (discGroup J A).X)
    (t : W ⟶ Over.mk (puncture A).left),
    action.act h (t ≫ x.frame) =
      (h ≫ ((baseChange (discSpec A).hom).map θ).hom.hom)⁻¹ • (t ≫ x.frame)

namespace IntegralAction

variable {θ : J ⟶ G} {x y : Framed G A} (a : IntegralAction θ x)

theorem compatible [IsAffineHom G.X.hom] [Flat J.X.hom]
    (b : IntegralAction θ y) (v : x.P ⟶ y.P) (hv : x.frame ≫ v.iso.hom = y.frame) :
    letI := a.action
    letI := b.action
    TwistedTorsor.Compatible (discGroup J A) v := by
  have : IsAffineHom y.P.X.hom := y.P.affine
  intro W h p
  exact x.ext_with_parameter (B := (discGroup J A).X) (Y := y.P.X)
    (fun j r => a.action.act j r ≫ v.iso.hom)
    (fun j r => b.action.act j (r ≫ v.iso.hom))
    (by intro Z U t j r; rw [← Category.assoc, SchemeAction.naturality])
    (by intro Z U t j r; rw [SchemeAction.naturality, Category.assoc])
    (by intro Z j g r; rw [a.commute, v.equivariant])
    (by intro Z j g r; rw [v.equivariant, b.commute])
    (by intro Z j t; rw [a.frame, v.equivariant, Category.assoc, hv, b.frame]) h p

/-- Twisting data for the specified extension of the action. -/
abbrev Twist (p : Framed J A) :=
  letI := a.action
  TwistedTorsor p.P x.P

theorem exists_twist [IsAffineHom J.X.hom] [IsAffineHom G.X.hom]
    (ht : TwistedTorsorStatement.{u}) (p : Framed J A) :
    Nonempty (a.Twist p) := by
  let := a.action
  exact ht p.P x.P a.commute

/-- The framed twist uses the image of the two frames under the quotient map. -/
def twist (p : Framed J A) (D : a.Twist p) : Framed G A :=
  letI := a.action
  ⟨D.Q, lift p.frame x.frame ≫ D.q⟩

theorem twist_rel [IsAffineHom G.X.hom] [Flat J.X.hom]
    (b : IntegralAction θ y) {p p' : Framed J A} (hp : p.Rel p') (hx : x.Rel y)
    (D : a.Twist p) (E : b.Twist p') :
    (a.twist p D).Rel (b.twist p' E) := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hx
  let := a.action
  let := b.action
  let e := D.map E u v (a.compatible b v hv)
  refine ⟨e, ?_⟩
  change (lift p.frame x.frame ≫ D.q) ≫ (D.map E u v (a.compatible b v hv)).iso.hom =
    lift p'.frame y.frame ≫ E.q
  rw [Category.assoc, D.lift_map, hu, hv]

end IntegralAction
end Framed
end Langlands.GroupScheme.Loop
