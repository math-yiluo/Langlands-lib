import Langlands.Endoscopy.CoTempered.FlagLiftProducts
import Langlands.Endoscopy.GenericIntertwining.NormalizedValueConjugationProof

/-! # Composition of transports on sets of parabolics -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.FlagLiftProducts
open GenericIntertwining

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {A B C : Inducing.{g,r} G}
  {V : Type r} [AddCommGroup V] [Module ℂ V]

section Translation
variable {D E : Parabolic G} {a : Lift D E}
  {π : Representation ℂ D.M V} {σ : Representation ℂ E.M V}
  {Q L : LeviParabolic D.M} {Q' L' : LeviParabolic E.M}

/-- A formulation on sections avoids iterated casts of the transported action. -/
def NaturalAt (g : G) (R : SameLeviFamily D.M π) (S : SameLeviFamily E.M σ)
    (Q L : LeviParabolic D.M) (Q' L' : LeviParabolic E.M) : Prop :=
  ∀ (f : Q.toParabolic.sections π) (f' : Q'.toParabolic.sections σ),
    (∀ x, Q'.toParabolic.eval σ f' x = Q.toParabolic.eval π f (g⁻¹ * x)) →
    ∀ x, L'.toParabolic.eval σ (S Q' L' f') x = L.toParabolic.eval π (R Q L f) (g⁻¹ * x)

theorem translated (e : σ = a.act π) (h : a.Transports Q Q') (f : Q.toParabolic.sections π) :
    ∃ f' : Q'.toParabolic.sections σ,
      ∀ x, Q'.toParabolic.eval σ f' x = Q.toParabolic.eval π f (a.rep⁻¹ * x) := by
  subst σ
  refine ⟨h.left π 1 f, fun x => ?_⟩
  rw [h.left_eval, one_smul]

theorem naturalAt_iff (e : σ = a.act π) (h : a.Transports Q Q') (k : a.Transports L L')
    (R : SameLeviFamily D.M π) (S : SameLeviFamily E.M σ) :
    NaturalAt (D := D) (E := E) a.rep R S Q L Q' L' ↔
    (k.left π 1).comp (R Q L) = (transported e S Q' L').comp (h.left π 1) := by
  subst σ
  constructor
  · intro hn
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change L'.toParabolic.eval (a.act π) (k.left π 1 (R Q L f)) x =
      L'.toParabolic.eval (a.act π) (S Q' L' (h.left π 1 f)) x
    rw [k.left_eval, one_smul]
    exact (hn f (h.left π 1 f) (fun y => by rw [h.left_eval, one_smul]) x).symm
  · intro hc f f' hf x
    have he : f' = h.left π 1 f := by
      apply Subtype.ext
      apply Subtype.ext
      funext y
      change Q'.toParabolic.eval (a.act π) f' y = Q'.toParabolic.eval (a.act π) (h.left π 1 f) y
      rw [h.left_eval, one_smul, hf]
    subst f'
    have ht := congrArg (fun t => L'.toParabolic.eval (a.act π) (t f) x) hc
    change L'.toParabolic.eval (a.act π) (k.left π 1 (R Q L f)) x =
      L'.toParabolic.eval (a.act π) (S Q' L' (h.left π 1 f)) x at ht
    rw [k.left_eval, one_smul] at ht
    exact ht.symm

end Translation

/-- Conjugation is required only between flags in the specified sets.
Every target flag has a preimage in the source set. -/
structure Transport (X : Model V A) (Y : Model V B) (g : G) where
  a : Lift X.D Y.D
  rep : a.rep = g
  act : Y.π = a.act X.π
  pull : ∀ Q' ∈ Y.flags, ∃ Q ∈ X.flags, a.Transports Q Q'
  natural : ∀ Q ∈ X.flags, ∀ L ∈ X.flags, ∀ Q' ∈ Y.flags, ∀ L' ∈ Y.flags,
    a.Transports Q Q' → a.Transports L L' →
    NaturalAt (D := X.D) (E := Y.D) a.rep X.R Y.R Q L Q' L'

namespace Transport
variable {X : Model V A} {Y : Model V B} {Z : Model V C} {g h : G}

def ofConjugates (a : Lift X.D Y.D) (ha : a.rep = g) (e : Y.π = a.act X.π)
    (hp : ∀ Q' ∈ Y.flags, ∃ Q ∈ X.flags, a.Transports Q Q')
    (hc : SameLeviFamily.Conjugates a X.R (transported e Y.R)) : Transport X Y g where
  a := a
  rep := ha
  act := e
  pull := hp
  natural Q _ L _ Q' _ L' _ u v := (naturalAt_iff e u v X.R Y.R).mpr (hc Q L Q' L' u v)

variable (u : Transport X Y g) (v : Transport Y Z h)

theorem target : u.a.pullback ∈ X.flags := by
  obtain ⟨Q, hQ, h⟩ := u.pull _ Y.source
  exact h.inj u.a.transports_pullback ▸ hQ

def toMove : Move X Y g where
  a := u.a
  rep := u.rep
  act := u.act
  target := u.target
  conjugates _ _ hQ hQ' t := (naturalAt_iff u.act u.a.transports_pullback t X.R Y.R).mp
    (u.natural _ u.target _ hQ _ Y.source _ hQ' u.a.transports_pullback t)

def composite : Lift X.D Z.D where
  rep := v.a.rep * u.a.rep
  carries x := by
    rw [u.a.carries, v.a.carries, mul_inv_rev]
    simp only [mul_assoc]

theorem middle {Q : LeviParabolic X.D.M} {Q' : LeviParabolic Y.D.M}
    {Q'' : LeviParabolic Z.D.M} (hv : v.a.Transports Q' Q'') :
    (u.composite v).Transports Q Q'' ↔ u.a.Transports Q Q' := by
  constructor
  · intro hw
    constructor
    · intro x
      rw [hv.parabolic]
      simpa only [composite, mul_inv_rev, mul_assoc] using hw.parabolic x
    · intro x
      rw [hv.radical]
      simpa only [composite, mul_inv_rev, mul_assoc] using hw.radical x
  · intro hu
    constructor
    · intro x
      rw [hu.parabolic, hv.parabolic]
      simp only [composite, mul_inv_rev, mul_assoc]
    · intro x
      rw [hu.radical, hv.radical]
      simp only [composite, mul_inv_rev, mul_assoc]

/-- The intermediate parabolics are pulled back from the last vertex.
Left translation of the original section gives the intermediate section. -/
def comp : Transport X Z (h * g) where
  a := u.composite v
  rep := congrArg₂ (· * ·) v.rep u.rep
  act := by
    rw [v.act, u.act]
    exact ((literal (a := u.a) (b := v.a) (w := u.composite v) rfl).act X.π).symm
  pull Q'' hQ'' := by
    obtain ⟨Q', hQ', hv⟩ := v.pull _ hQ''
    obtain ⟨Q, hQ, hu⟩ := u.pull _ hQ'
    exact ⟨Q, hQ, (u.middle v hv).mpr hu⟩
  natural Q hQ L hL Q'' hQ'' L'' hL'' hw hw' f f'' hf x := by
    obtain ⟨Q', hQ', hv⟩ := v.pull _ hQ''
    obtain ⟨L', hL', hv'⟩ := v.pull _ hL''
    have hu := (u.middle v hv).mp hw
    have hu' := (u.middle v hv').mp hw'
    obtain ⟨f', hf'⟩ := translated u.act hu f
    have h₁ := u.natural _ hQ _ hL _ hQ' _ hL' hu hu' f f' hf'
    have h₂ := v.natural _ hQ' _ hL' _ hQ'' _ hL'' hv hv' f' f''
      (fun y => by rw [hf, hf']; simp only [composite, mul_inv_rev, mul_assoc]) x
    rw [h₂, h₁]
    simp only [composite, mul_inv_rev, mul_assoc]

end Transport

/-- The representative determines the move, including its Weyl value. -/
instance {X : Model V A} {Y : Model V B} {g : G} : Subsingleton (Move X Y g) where
  allEq u v := by
    obtain ⟨⟨a, _⟩, rfl, _⟩ := u
    obtain ⟨⟨b, _⟩, hb, _⟩ := v
    change b = a at hb
    subst b
    rfl

theorem Move.weyl_eq {X : Model V A} {Y : Model V B} {g h : G}
    (u : Move X Y g) (v : Move X Y h) {c d : ℂ} (he : g = h) (hs : c = d) :
    u.weyl c = v.weyl d := by
  subst h d
  rw [Subsingleton.elim u v]

/-- The vertices may be labelled separately, even if some induced modules
coincide. Only the endpoint models are shared between the two chains. -/
def Transport.four (T : Rectangle.{g,r} G)
    {X₂ : Model V T.P₂} {X₁ : Model V T.P₁} {X₀ : Model V T.P₀}
    {Y₂ : Model V T.wP₂} {Y₁ : Model V T.wP₁} {Y₀ : Model V T.wP₀}
    {x y z t x' y' : G} (a : Transport X₂ X₁ x) (b : Transport X₁ X₀ y)
    (c : Transport X₀ Y₀ z) (s : Transport X₂ Y₂ t)
    (a' : Transport Y₂ Y₁ x') (b' : Transport Y₁ Y₀ y')
    (hr : z * (y * x) = y' * (x' * t))
    {i j k l i' j' : ℂ} (hk : k * (j * i) = j' * (i' * l))
    (ha : T.reorder = (a.toMove.weyl i).op) (hb : T.long = (b.toMove.weyl j).op)
    (hc : T.bottom = (c.toMove.weyl k).op) (hs : T.sorted = (s.toMove.weyl l).op)
    (ha' : T.reorder' = (a'.toMove.weyl i').op) (hb' : T.long' = (b'.toMove.weyl j').op) :
    T.FourProducts := by
  let u := a.comp b
  let v := s.comp a'
  let w := u.comp c
  let w' := v.comp b'
  refine ⟨_, _, _, _, _, _, u.toMove.weyl (j * i), v.toMove.weyl (i' * l),
    w.toMove.weyl (k * (j * i)), ?_, ?_, ?_, ?_, ha, hb, hc, hs, ha', hb'⟩
  · exact (a.toMove.comp b.toMove u.toMove i j).compatible
  · exact (u.toMove.comp c.toMove w.toMove (j * i) k).compatible
  · exact (s.toMove.comp a'.toMove v.toMove l i').compatible
  · rw [w.toMove.weyl_eq w'.toMove hr hk]
    exact (v.toMove.comp b'.toMove w'.toMove (i' * l) j').compatible

/-- The domain of the multiplication law is generated by the individual
transport tests. No new tests are needed for products of the lifts. -/
def systemOfModels (objects : Set (Inducing.{g,r} G)) (model : ∀ A ∈ objects, Model V A) :
    System G V where
  objects := objects
  model := model
  allowed A B g := ∃ (hA : A ∈ objects) (hB : B ∈ objects),
    Nonempty (Transport (model A hA) (model B hB) g)
  ends h := by
    obtain ⟨ha,hb,_⟩ := h
    exact ⟨ha,hb⟩
  closed u v := by
    obtain ⟨ha,hb,⟨u⟩⟩ := u
    obtain ⟨_,hc,⟨v⟩⟩ := v
    exact ⟨ha,hc,⟨u.comp v⟩⟩
  move h := (Classical.choice h.choose_spec.choose_spec).toMove

end Langlands.Endoscopy.CoTempered.MainDiagram.FlagLiftProducts
