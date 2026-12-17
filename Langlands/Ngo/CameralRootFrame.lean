import Langlands.Ngo.CameralFamily
import Langlands.Ngo.PointedTranslation
import Langlands.Ngo.PointedOrbitProof

/-! # Testing the root condition in a single geometric frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open RootPairing (weylGroup)
universe u v w z

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E : Type v} [Group D] [Group E] {ρ : EtaleRightTorsor S D} {Q : EtaleRightTorsor S E}
  {a : D →* P.Aut} {θ : E →* D} {A : ToralTwist f ρ a}
  {δ : Q.ChangeOfGroup ρ θ} {T U : Over S} {c : T ⟶ A.base.bundle}

omit [Finite I] in
theorem weylAction_ofIdx (d : D) (i : I) :
    weylAction a d (weylGroup.ofIdx P i) = weylGroup.ofIdx P ((a d).indexEquiv i) := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  ext x
  change (a d).weightEquiv (P.reflection i ((a d).weightEquiv.symm x)) =
    P.reflection ((a d).indexEquiv i) x
  rw [(a d).weightEquiv_reflection, LinearEquiv.apply_symm_apply]

namespace Frame

lemma move_inl (p : Frame A δ c) (w : P.weylGroup) :
    p.move (SemidirectProduct.inl w) = p.weyl w := by
  apply ext
  · exact Q.act_one _
  · rw [move_x, weylLift_apply]
    simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, mul_one]
    rfl

lemma fixed_of_move_inr (p : Frame A δ c) (d : E) (i : I)
    (h : (p.move (SemidirectProduct.inr d)).weyl (weylGroup.ofIdx P i) =
      p.move (SemidirectProduct.inr d)) :
    p.weyl (weylGroup.ofIdx P ((a (θ d)).indexEquiv i)) = p := by
  let w := weylGroup.ofIdx P i
  have hmul : (SemidirectProduct.inr d : P.weylGroup ⋊[weylAction (a.comp θ)] E) *
      SemidirectProduct.inl w = SemidirectProduct.inl (weylAction (a.comp θ) d w) *
        SemidirectProduct.inr d := by
    ext <;> simp
  rw [← move_inl, move_mul, hmul, ← move_mul] at h
  have h' := congrArg (fun p : Frame A δ c => p.move (SemidirectProduct.inr d)⁻¹) h
  rw [move_mul, mul_inv_cancel, move_one, move_mul, mul_inv_cancel, move_one, move_inl] at h'
  unfold w at h'
  rw [weylAction_ofIdx] at h'
  exact h'

end Frame

/-- For a given geometric point it suffices to test all lifts in one frame. -/
theorem root_at_of_frame (y : families A δ c) {L : Type u} [Field L]
    {r : Spec (.of L) ⟶ S} (g : Over.mk r ⟶ T) (s : Q.F.obj (op (Over.mk r)))
    (h : ∀ (p : Frame A δ (g ≫ c)), p.s = s → ∀ i : I,
      p.weyl (weylGroup.ofIdx P i) = p → y.val _ g p (.ofAdd (P.root i)) = 1)
    (p : Frame A δ (g ≫ c)) (i : I) (hi : p.weyl (weylGroup.ofIdx P i) = p) :
    y.val _ g p (.ofAdd (P.root i)) = 1 := by
  have : Nonempty (Over.mk r).left := ⟨IsLocalRing.closedPoint L⟩
  have : Subsingleton (Over.mk r).left := inferInstanceAs (Subsingleton (PrimeSpectrum L))
  obtain ⟨d, hd, -⟩ := Q.existsUnique_const p.s s
  let q := p.move (SemidirectProduct.inr d)
  have hq : q.move (SemidirectProduct.inr d⁻¹) = p := by
    unfold q
    rw [Frame.move_mul, ← map_mul, mul_inv_cancel, map_one, Frame.move_one]
  have hf := q.fixed_of_move_inr d⁻¹ i (by rw [hq]; exact hi)
  have hy := y.property.2 g q (SemidirectProduct.inr d⁻¹) (P.root i)
  rw [hq, weylLift_apply, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    Subgroup.coe_one, one_mul] at hy
  refine hy.trans ?_
  have hr : ((a.comp θ) d⁻¹).weightEquiv (P.root i) =
      P.root ((a (θ d⁻¹)).indexEquiv i) :=
    (RootPairing.Equiv.root_indexEquiv_eq_smul (P := P) i (a (θ d⁻¹))).symm
  rw [hr]
  exact h q hd _ hf

/-- A chosen section on the original test determines enough geometric frames. -/
theorem mem_rootFamilies_iff_frame (s : Q.F.obj (op T)) (y : families A δ c) :
    y ∈ rootFamilies A δ c ↔ ∀ (L : Type u) [Field L] [IsAlgClosed L]
      (r : Spec (.of L) ⟶ S) (g : Over.mk r ⟶ T) (p : Frame A δ (g ≫ c)),
      p.s = Q.F.map g.op s → ∀ i : I, p.weyl (weylGroup.ofIdx P i) = p →
        y.val _ g p (.ofAdd (P.root i)) = 1 := by
  constructor
  · exact fun h L _ _ r g p _ => h L r g p
  · exact fun h L _ _ r g => root_at_of_frame y g _ (h L r g)

/-- Auxiliary frames detect as well as preserve the root condition. -/
theorem reframe_mem_iff (δ : Q.ChangeOfGroup ρ θ) (c : T ⟶ A.base.bundle)
    (y : families A (.id ρ) c) :
    reframe δ c y ∈ rootFamilies A δ c ↔ y ∈ rootFamilies A (.id ρ) c := by
  refine ⟨?_, reframe_mem δ c⟩
  intro h L _ _ r g
  obtain ⟨s⟩ := PointedOrbit.nonempty_frame Q r
  apply root_at_of_frame y g (δ.map.app _ s)
  intro p hp i hi
  let q : Frame A δ (g ≫ c) := ⟨s, p.x, by rw [← hp]; exact p.covers⟩
  have hq : q.outer = p := Frame.ext hp.symm rfl
  have hfix : q.weyl (weylGroup.ofIdx P i) = q := by
    have hx := congrArg Frame.x hi
    exact Frame.ext rfl hx
  have hh := h L r g q i hfix
  change y.val _ g q.outer (.ofAdd (P.root i)) = 1 at hh
  rwa [hq] at hh

end Langlands.Ngo.Cameral
