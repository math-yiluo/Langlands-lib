import Langlands.Ngo.CameralFamily
import Langlands.Ngo.CameralTransfer

/-! # Restriction of cameral families in common frames -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory AlgebraicGeometry Opposite
universe u v w z t

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {I : Type v} [Finite I] {J : Type w} [Finite J]
  {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {G : RootDatum I X Y} {H : RootDatum J X Y} (h : IsRootSubdatum G H)
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E C : Type t} [Group D] [Group E] [Group C]
  {ρ : EtaleRightTorsor S D} {σ : EtaleRightTorsor S E} {Q : EtaleRightTorsor S C}
  {a : D →* G.Aut} {b : E →* H.Aut} {θ : C →* D} {φ : C →* E}
  (A : ToralTwist f ρ a) (B : ToralTwist f σ b)
  (δ : Q.ChangeOfGroup ρ θ) (η : Q.ChangeOfGroup σ φ)
  (ν : B.base.bundle ⟶ A.base.bundle) {T U : Over S}

/-- Split transfer in common frames and compatibility of the two actions on
characters. The matching ambient label may include a Weyl correction. -/
def IsFramedTransfer : Prop :=
  (∀ {T : Over S} (s : Q.F.obj (op T)) (x : T ⟶ (Over.pullback f).obj (toralBase k H)),
    B.base.chart (η.map.app _ s) x ≫ ν =
      A.base.chart (δ.map.app _ s) (x ≫ (Over.pullback f).map (transferBase k h))) ∧
  ∀ q : H.weylGroup ⋊[weylAction (b.comp φ)] C,
    ∃ r : G.weylGroup ⋊[weylAction (a.comp θ)] C, r.right = q.right ∧
      (weylLift (a.comp θ) r).weightEquiv = (weylLift (b.comp φ) q).weightEquiv

omit [Finite I] [Finite J] in
theorem cover_transfer : toralCover k H ≫ transferBase k h = toralCover k G := by
  unfold transferBase toralTransfer toralCover
  rw [← Functor.map_comp]
  rfl

variable {h A B δ η ν} (l : IsFramedTransfer h A B δ η ν)
  {c : T ⟶ B.base.bundle} {d : T ⟶ A.base.bundle}

namespace Frame

/-- Retain the common frame and split Cartan point and change the base parameter. -/
def transfer (p : Frame B η c) (hc : c ≫ ν = d) : Frame A δ d where
  s := p.s
  x := p.x
  covers := by
    refine Eq.trans ?_ ((congrArg (· ≫ ν) p.covers).trans hc)
    rw [l.1, Category.assoc, ← Functor.map_comp, cover_transfer]

omit [Finite I] [Finite J] in
private theorem transport_eq {g : G.Aut} {j : H.Aut} (hw : g.weightEquiv = j.weightEquiv) :
    (toralSpaceTransport k G g⁻¹).asIso.hom = (toralSpaceTransport k H j⁻¹).asIso.hom := by
  rw [toralSpaceTransport_hom, toralSpaceTransport_hom, inv_inv, inv_inv]
  exact congrArg (fun e : X ≃ₗ[ℤ] X => (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (toralMap k e.toLinearMap)).op) hw

theorem transfer_move (p : Frame B η c) (hc : c ≫ ν = d)
    (q : H.weylGroup ⋊[weylAction (b.comp φ)] C)
    (r : G.weylGroup ⋊[weylAction (a.comp θ)] C) (hr : r.right = q.right)
    (hw : (weylLift (a.comp θ) r).weightEquiv = (weylLift (b.comp φ) q).weightEquiv) :
    (p.move q).transfer l hc = (p.transfer l hc).move r := by
  apply ext
  · exact congrArg (fun z => Q.act p.s (LocallyConstant.const _ z)) hr.symm
  · change (p.move q).x = _
    rw [move_x, move_x, transport_eq hw]
    rfl

theorem transfer_weyl (p : Frame B η c) (hc : c ≫ ν = d) (w : H.weylGroup) :
    (p.weyl w).transfer l hc = (p.transfer l hc).weyl (weylInclusion h w) := by
  apply ext
  · rfl
  change p.x ≫ (Over.pullback f).map (toralSpaceTransport k H w.val⁻¹).asIso.hom =
    p.x ≫ (Over.pullback f).map (toralSpaceTransport k G (weylInclusion h w).val⁻¹).asIso.hom
  rw [transport_eq (weylInclusion_weight h w)]

end Frame

/-- Restriction of equivariant families from the ambient group. -/
def transferFamilies (c : T ⟶ B.base.bundle) : families A δ (c ≫ ν) →* families B η c where
  toFun y := ⟨fun _ g p => y.val _ g (p.transfer l (Category.assoc g c ν)), by
    constructor
    · intro U V g p m χ
      exact y.property.1 g (p.transfer l (Category.assoc g c ν)) m χ
    · intro U g p q χ
      obtain ⟨r, hr, hw⟩ := l.2 q
      dsimp only
      rw [Frame.transfer_move l p _ q r hr hw, ← hw]
      exact y.property.2 _ _ _ _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem transferFamilies_mem (c : T ⟶ B.base.bundle) {y : families A δ (c ≫ ν)}
    (hy : y ∈ rootFamilies A δ (c ≫ ν)) : transferFamilies l c y ∈ rootFamilies B η c := by
  intro L _ _ r g p j hj
  obtain ⟨i, hi, hi'⟩ := h.2 j
  have hw := p.transfer_weyl l (Category.assoc g c ν) (RootPairing.weylGroup.ofIdx H j)
  rw [hj, weylInclusion_ofIdx h hi hi'] at hw
  have Hval := hy L r g _ i hw.symm
  rw [hi] at Hval
  exact Hval

/-- Restriction to families satisfying the reflection conditions. -/
def transferRootFamilies (c : T ⟶ B.base.bundle) :
    rootFamilies A δ (c ≫ ν) →* rootFamilies B η c :=
  ((transferFamilies l c).comp (rootFamilies A δ (c ≫ ν)).subtype).codRestrict _
    (fun y => transferFamilies_mem l c y.property)

end Langlands.Ngo.Cameral
