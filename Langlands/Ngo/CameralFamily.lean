import Langlands.Ngo.CameralFrame
import Langlands.Ngo.CameralTorus

/-! # Equivariant torus values on cameral frames -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
universe u v w z

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E : Type v} [Group D] [Group E] {ρ : EtaleRightTorsor S D} {Q : EtaleRightTorsor S E}
  {a : D →* P.Aut} {θ : E →* D} (A : ToralTwist f ρ a)
  (δ : Q.ChangeOfGroup ρ θ) {T U V : Over S} (c : T ⟶ A.base.bundle)

/-- A split torus value for each frame and lift over each test of `c`. -/
abbrev Values := ∀ (U : Over S) (g : U ⟶ T), Frame A δ (g ≫ c) →
  (Multiplicative X →* (Γ(U.left, ⊤))ˣ)

/-- Equivariant morphisms from the framed cover to the split torus, given
on all tests. Naturality is imposed even for nonreduced test schemes. -/
def families : Subgroup (Values A δ c) where
  carrier := {y |
    (∀ {U V : Over S} (g : U ⟶ T) (p : Frame A δ (g ≫ c)) (h : V ⟶ U) (χ : X),
      y V (h ≫ g) (p.restrict h (Category.assoc h g c).symm) (Multiplicative.ofAdd χ) =
        Units.map h.left.appTop.hom.toMonoidHom (y U g p (Multiplicative.ofAdd χ))) ∧
    (∀ {U : Over S} (g : U ⟶ T) (p : Frame A δ (g ≫ c))
        (q : P.weylGroup ⋊[weylAction (a.comp θ)] E) (χ : X),
      y U g (p.move q) (Multiplicative.ofAdd χ) =
        y U g p (Multiplicative.ofAdd ((weylLift (a.comp θ) q).weightEquiv χ)))}
  one_mem' := by constructor <;> intros <;> simp
  mul_mem' := by
    rintro y z ⟨hy, ey⟩ ⟨hz, ez⟩
    constructor <;> intros <;> simp only [Pi.mul_apply, MonoidHom.mul_apply, map_mul, hy, hz, ey, ez]
  inv_mem' := by
    rintro y ⟨hy, ey⟩
    constructor <;> intros <;> simp only [Pi.inv_apply, MonoidHom.inv_apply, map_inv, hy, ey]

/-- The root condition at geometric points of the framed cover. -/
def rootFamilies : Subgroup (families A δ c) where
  carrier := {y | ∀ (L : Type u) [Field L] [IsAlgClosed L]
    (r : Spec (CommRingCat.of L) ⟶ S) (g : Over.mk r ⟶ T) (p : Frame A δ (g ≫ c)) (i : I),
    p.weyl (RootPairing.weylGroup.ofIdx P i) = p →
      y.val _ g p (Multiplicative.ofAdd (P.root i)) = 1}
  one_mem' := by intros L _ _ r g p i hi; rfl
  mul_mem' := by
    intro y z hy hz L _ _ r g p i hi
    exact (congrArg₂ (· * ·) (hy L r g p i hi) (hz L r g p i hi)).trans (one_mul _)
  inv_mem' := by
    intro y hy L _ _ r g p i hi
    exact (congrArg Inv.inv (hy L r g p i hi)).trans inv_one

variable {A δ c}

/-- The same split lift in the induced outer frame. -/
def Frame.outer (p : Frame A δ c) : Frame A (.id ρ) c where
  s := δ.map.app _ p.s
  x := p.x
  covers := p.covers

theorem Frame.outer_restrict (p : Frame A δ c) {b : U ⟶ A.base.bundle}
    (g : U ⟶ T) (h : g ≫ c = b) :
    (p.restrict g h).outer = p.outer.restrict g h := by
  apply Frame.ext
  · change δ.map.app _ (Q.F.map g.op p.s) = ρ.F.map g.op (δ.map.app _ p.s)
    rw [NatTrans.naturality_apply]
  · rfl

theorem Frame.outer_move (p : Frame A δ c) (q : P.weylGroup ⋊[weylAction (a.comp θ)] E) :
    (p.move q).outer = p.outer.move ⟨q.left, θ q.right⟩ :=
  Frame.ext (δ.map_act p.s (LocallyConstant.const _ q.right)) rfl

variable (δ c)

/-- Pull back along the map of framed covers induced by the torsor map. -/
def reframe : families A (.id ρ) c →* families A δ c where
  toFun y := ⟨fun U g p => y.val U g p.outer, by
    constructor
    · intro U V g p h χ
      dsimp only
      rw [Frame.outer_restrict]
      exact y.property.1 g p.outer h χ
    · intro U g p q χ
      dsimp only
      rw [Frame.outer_move]
      exact y.property.2 g p.outer ⟨q.left, θ q.right⟩ χ⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem reframe_mem {y : families A (.id ρ) c} (hy : y ∈ rootFamilies A (.id ρ) c) :
    reframe δ c y ∈ rootFamilies A δ c := by
  intro L _ _ r g p i hi
  exact hy L r g p.outer i (congrArg Frame.outer hi)

/-- The induced homomorphism between the subgroups with the root condition. -/
def reframeRoot : rootFamilies A (.id ρ) c →* rootFamilies A δ c :=
  ((reframe δ c).comp (rootFamilies A (.id ρ) c).subtype).codRestrict _
    (fun y => reframe_mem δ c y.property)

end Langlands.Ngo.Cameral
