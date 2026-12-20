import Langlands.GroupScheme.Loop.CameralFrameMap
import Langlands.Ngo.Local.CameralApproximationProof

/-! # From adic approximation to a map on cameral frames -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry Langlands.Ngo Langlands.Ngo.ToralTwist
open Langlands.Ngo.Cameral Langlands.Ngo.Local
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.GroupScheme.Loop.CameralFrameMap

attribute [local instance] finite_weylGroup

variable {k kv : Type u} [Field k] [Field kv] [Algebra k kv]
  {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor (Spec (CommRingCat.of (PowerSeries kv))) D}
  {a : D →* P.Aut} {A : ToralTwist (discStructure k kv) ρ a}
  (W : A.Weyl) {T U V : Over (Spec (CommRingCat.of (PowerSeries kv)))}
  {c d : T ⟶ A.base.bundle}
  {e : pullback d.left A.cover.left ≅ pullback c.left A.cover.left}

/-- The equivariance and reduction modulo the uniformizer furnished by cameral approximation. -/
abbrev Adic (e : pullback d.left A.cover.left ≅ pullback c.left A.cover.left) : Prop :=
  IsAdicCoverIso (Ideal.span {PowerSeries.X}) 0 (overFiberOperation A.cover W.action.hom)
    (overFiberOperation_preserves A.cover _ W.invariant) T.hom e

private def input (g : U ⟶ T) {b : U ⟶ A.base.bundle} (h : g ≫ d = b)
    (p : Frame A (.id ρ) b) : U.left ⟶ pullback d.left A.cover.left :=
  pullback.lift g.left p.lift.left (congrArg Over.Hom.left (h.trans p.lift_cover.symm))

variable {W} (he : Adic W e)

private def image (g : U ⟶ T) {b b' : U ⟶ A.base.bundle} (h : g ≫ d = b) (h' : g ≫ c = b')
    (p : Frame A (.id ρ) b) : A.Lifts b' := by
  let z := input g h p ≫ e.hom ≫ pullback.snd _ _
  have hz : z ≫ A.cover.left = b'.left := by
    unfold z
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc e.hom,
      he.1, ← Category.assoc, input, pullback.lift_fst]
    exact congrArg Over.Hom.left h'
  exact ⟨Over.homMk z (by rw [← Over.w A.cover, ← Category.assoc, hz, Over.w]), Over.OverMorphism.ext hz⟩

private theorem input_move (g : U ⟶ T) {b : U ⟶ A.base.bundle} (h : g ≫ d = b)
    (p : Frame A (.id ρ) b) (q : P.weylGroup ⋊[Langlands.Ngo.weylAction a] D)
    (r : U ⟶ W.group.X) (hr : r = W.chart p.s (ConstantFinite.point U q.left⁻¹))
    (t : r.left ≫ W.group.X.hom = (input g h p ≫ pullback.snd _ _) ≫ A.cover.left ≫ A.base.bundle.hom) :
    input g h (p.move q) = actOnFiber (overFiberOperation A.cover W.action.hom)
      (overFiberOperation_preserves A.cover _ W.invariant) r.left (input g h p) t := by
  subst r
  apply pullback.hom_ext
  · simp only [input, actOnFiber, pullback.lift_fst]
  rw [cameralAction_snd W, input, pullback.lift_snd, Frame.move_lift p W]
  apply congrArg (fun z => (W.action.act (W.chart p.s (ConstantFinite.point U q.left⁻¹)) z).left)
  apply Over.OverMorphism.ext
  exact (pullback.lift_snd _ _ _).symm

include he in
private theorem image_move (g : U ⟶ T) {b b' : U ⟶ A.base.bundle} (h : g ≫ d = b) (h' : g ≫ c = b')
    (p : Frame A (.id ρ) b) (q : P.weylGroup ⋊[Langlands.Ngo.weylAction a] D) :
    (image he g h h' (p.move q)).val = W.action.act (W.chart p.s (ConstantFinite.point U q.left⁻¹))
      (image he g h h' p).val := by
  let r := W.chart p.s (ConstantFinite.point U q.left⁻¹)
  have t : r.left ≫ W.group.X.hom = (input g h p ≫ pullback.snd _ _) ≫ A.cover.left ≫ A.base.bundle.hom := by
    rw [Over.w, input, pullback.lift_snd, Over.w, Over.w]
  have t' : r.left ≫ W.group.X.hom = ((input g h p ≫ e.hom) ≫ pullback.snd _ _) ≫
      A.cover.left ≫ A.base.bundle.hom := by
    rw [Over.w, Category.assoc, Over.w]
    exact (image he g h h' p).val.w.symm
  apply Over.OverMorphism.ext
  change input g h (p.move q) ≫ e.hom ≫ pullback.snd _ _ = _
  rw [input_move g h p q r rfl t, ← Category.assoc, he.2.1 U.left r.left _ t t',
    cameralAction_snd W r]
  apply congrArg (fun z => (W.action.act r z).left)
  apply Over.OverMorphism.ext
  exact Category.assoc _ _ _

/-- Act on the Cartan lift by the given cover isomorphism and retain the outer frame. -/
def ofAdic : CameralFrameMap d c where
  map g _ _ h h' p := Frame.ofLift p.s (image he g h h' p)
  naturality g _ _ h h' p l _ _ hz hz' := by
    refine Frame.ext_lift rfl ?_
    rw [Frame.ofLift_lift, Frame.restrict_lift, Frame.ofLift_lift]
    apply Over.OverMorphism.ext
    change input (d := d) (l ≫ g) (by rw [Category.assoc, h, hz]) (p.restrict l hz) ≫ e.hom ≫ pullback.snd _ _ =
      l.left ≫ input g h p ≫ e.hom ≫ pullback.snd _ _
    rw [← Category.assoc l.left]
    refine congrArg (· ≫ e.hom ≫ pullback.snd _ _) ?_
    apply pullback.hom_ext <;> simp only [input, Category.assoc, pullback.lift_fst,
      pullback.lift_snd, Over.comp_left, Frame.restrict_lift]
  move g _ _ h h' p q := by
    refine Frame.ext_lift rfl ?_
    rw [Frame.ofLift_lift, Frame.move_lift _ W, Frame.ofLift_lift]
    exact image_move he g h h' p q

theorem ofAdic_frame (g : U ⟶ T) {b b' : U ⟶ A.base.bundle} (h : g ≫ d = b) (h' : g ≫ c = b')
    (p : Frame A (.id ρ) b) : ((ofAdic he).map g h h' p).s = p.s := rfl

theorem ofAdic_identity (g : U ⟶ T) (h : g ≫ d = g ≫ c)
    (ht : FactorsModPow (Ideal.span {PowerSeries.X}) 0 U.hom) :
    (ofAdic he).IdentityOver g h := by
  intro V l p
  refine Frame.ext_lift rfl ?_
  change (Frame.ofLift p.s (image he (l ≫ g) (by rw [Category.assoc, h]) (Category.assoc _ _ _) p)).lift = p.lift
  rw [Frame.ofLift_lift]
  apply Over.OverMorphism.ext
  have hd : (l ≫ g) ≫ d = l ≫ g ≫ c := by rw [Category.assoc, h]
  have hx : FactorsModPow (Ideal.span {PowerSeries.X}) 0
      (input (l ≫ g) hd p ≫ pullback.fst _ _ ≫ T.hom) := by
    rw [← Category.assoc, input, pullback.lift_fst, Over.comp_left, Category.assoc, Over.w]
    obtain ⟨z, hz⟩ := ht
    exact ⟨l.left ≫ z, by rw [Category.assoc, hz]⟩
  exact (he.2.2 0 le_rfl V.left (input (l ≫ g) hd p) hx).trans (pullback.lift_snd _ _ _)

section Approximation

variable [Finite k] [FiniteDimensional k kv]
  [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y] [P.IsReduced]

/-- Uniform precision giving transport in the same outer frame with the identity on
    every test over the special fibre, even after extending the constants. -/
theorem uniform (b : P.Base) (hb : GoodCharacteristic k b) (W : A.Weyl)
    (x : Over.mk (𝟙 _) ⟶ A.base.bundle) (hx : GenericallyRegular A x) :
    ∃ N : ℕ, 1 < N ∧ ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
      (c d : Over.mk (discExtensionMap k kv k') ⟶ A.base.bundle),
      c.left = discExtensionMap k kv k' ≫ x.left →
      discReduction k kv k' N ≫ d.left = discReduction k kv k' N ≫ c.left →
      discReduction k kv k' 1 ≫ d.left = discReduction k kv k' 1 ≫ c.left ∧
      ∃ F : CameralFrameMap d c,
        (∀ {U} (g : U ⟶ Over.mk (discExtensionMap k kv k')) (p : Frame A (.id ρ) (g ≫ d)),
          (F.map g rfl rfl p).s = p.s) ∧
        ∀ {U} (g : U ⟶ Over.mk (discExtensionMap k kv k')) (h : g ≫ d = g ≫ c),
          FactorsModPow (Ideal.span {PowerSeries.X}) 0 U.hom → F.IdentityOver g h := by
  obtain ⟨N, hN, h⟩ := CameralApproximation.cameralApproximation k kv P b hb ρ a A W x hx 1 Nat.zero_lt_one
  refine ⟨N, hN, ?_⟩
  intro k' _ _ _ c d hc hd
  refine ⟨discReduction_eq_of_le hN.le hd, ?_⟩
  have he : ∃ e : pullback d.left A.cover.left ≅ pullback c.left A.cover.left, Adic W e := by
    have h₀ := h k' d.left d.w (hd.trans (by rw [hc]))
    obtain ⟨i, hi, _⟩ := h₀
    unfold Adic
    rw [hc]
    exact ⟨i, hi⟩
  obtain ⟨e, he⟩ := he
  exact ⟨ofAdic he, fun g p => ofAdic_frame he g rfl rfl p, fun g h => ofAdic_identity he g h⟩

end Approximation

end Langlands.GroupScheme.Loop.CameralFrameMap
