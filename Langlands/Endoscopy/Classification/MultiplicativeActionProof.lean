import Langlands.Endoscopy.Classification.MultiplicativeActionStatement

/-! # Proof of the multiplicative action by paired normalized self-intertwiners -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical

universe u v w i g r o a

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators)
    {x : Key K} (p : B.Presentation x) (c : p.Class)

/-- The paired operator `R_P(w, π)` with the extension attached to a residual component. -/
def pairedOp (h : p.Normalizer) : Module.End ℂ (R.Space p c) :=
  ((ParabolicModel.inflate (R.extension p h.2 (Multiplicative.toAdd h.1) c).toIntertwiningMap).comp
    (R.normalized p h.2 c)).toLinearMap

theorem selfMap_eq_pairedOp (u : p.Word) :
    (R.selfMap p u c).toLinearMap = R.pairedOp p c (p.word u) := rfl

theorem pairedOp_apply (h : p.Normalizer) (f : R.Space p c) (g : (B.group x).X) :
    (R.pairedOp p c h f).1.1 g =
      (R.extension p h.2 (Multiplicative.toAdd h.1) c).toLinearEquiv
        ((R.normalized p h.2 c f).1.1 g) := rfl

theorem pairedOp_eq (h : p.Normalizer) (f : R.Space p c) :
    R.pairedOp p c h f = ParabolicModel.inflate
      (R.extension p h.2 (Multiplicative.toAdd h.1) c).toIntertwiningMap
      (R.normalized p h.2 c f) := rfl

variable {R p c}

theorem space_ext {f f' : R.Space p c} (h : ∀ g, f.1.1 g = f'.1.1 g) : f = f' :=
  Subtype.ext (Subtype.ext (funext h))

theorem extension_one (hE : R.ExtensionMultiplicative p c) (v) :
    (R.extension p 1 0 c).toLinearEquiv v = v := by
  have h := hE 0 0 1 1 v
  rw [mul_one, add_zero] at h
  exact ((R.extension p 1 0 c).toLinearEquiv.injective h).symm

theorem pairedOp_one (hU : R.NormalizedUnit p c) (hE : R.ExtensionMultiplicative p c) :
    R.pairedOp p c 1 = 1 := by
  refine LinearMap.ext fun f => space_ext fun g => ?_
  change (R.extension p 1 0 c).toLinearEquiv ((R.normalized p 1 c f).1.1 g) = f.1.1 g
  rw [hU f g]
  exact extension_one hE _

theorem pairedOp_mul_apply {T : R.Translates p c} (hN : T.Natural) (hC : T.Composes)
    (hE : R.ExtensionMultiplicative p c) (a a' : Multiplicative (B.P p.residual).family.Full)
    (w w' : p.Weyl) (f : R.Space p c) (g : (B.group x).X) :
    (R.pairedOp p c ((a, w) * (a', w')) f).1.1 g =
      (R.pairedOp p c (a, w) (R.pairedOp p c (a', w') f)).1.1 g :=
  calc (R.pairedOp p c ((a, w) * (a', w')) f).1.1 g
      = (R.extension p (w * w') (Multiplicative.toAdd a + Multiplicative.toAdd a') c).toLinearEquiv
          ((R.normalized p (w * w') c f).1.1 g) := R.pairedOp_apply p c _ f g
    _ = (R.extension p (w * w') (Multiplicative.toAdd a + Multiplicative.toAdd a') c).toLinearEquiv
          ((T.op w w' (R.normalized p w' c f)).1.1 g) := congrArg _ (hC w w' f g)
    _ = (R.extension p w (Multiplicative.toAdd a) c).toLinearEquiv
          ((R.extension p w' (Multiplicative.toAdd a') c).toLinearEquiv
            ((T.op w w' (R.normalized p w' c f)).1.1 g)) := hE _ _ w w' _
    _ = (R.extension p w (Multiplicative.toAdd a) c).toLinearEquiv
          ((R.normalized p w c (ParabolicModel.inflate
            (R.extension p w' (Multiplicative.toAdd a') c).toIntertwiningMap
            (R.normalized p w' c f))).1.1 g) := congrArg _ (hN w w' _ _ g).symm
    _ = (R.extension p w (Multiplicative.toAdd a) c).toLinearEquiv
          ((R.normalized p w c (R.pairedOp p c (a', w') f)).1.1 g) :=
          congrArg (fun y => (R.extension p w (Multiplicative.toAdd a) c).toLinearEquiv
            ((R.normalized p w c y).1.1 g)) (R.pairedOp_eq p c (a', w') f).symm
    _ = (R.pairedOp p c (a, w) (R.pairedOp p c (a', w') f)).1.1 g :=
          (R.pairedOp_apply p c (a, w) (R.pairedOp p c (a', w') f) g).symm

theorem pairedOp_mul {T : R.Translates p c} (hN : T.Natural) (hC : T.Composes)
    (hE : R.ExtensionMultiplicative p c) (h h' : p.Normalizer) :
    R.pairedOp p c (h * h') = R.pairedOp p c h * R.pairedOp p c h' :=
  LinearMap.ext fun f => space_ext (pairedOp_mul_apply hN hC hE h.1 h'.1 h.2 h'.2 f)

/-- The homomorphism of the statement. -/
def action (hU : R.NormalizedUnit p c) {T : R.Translates p c} (hN : T.Natural)
    (hC : T.Composes) (hE : R.ExtensionMultiplicative p c) :
    p.Normalizer →* Module.End ℂ (R.Space p c) where
  toFun := R.pairedOp p c
  map_one' := pairedOp_one hU hE
  map_mul' := pairedOp_mul hN hC hE

theorem multiplicativeAction : MultiplicativeActionStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R x p c hU ⟨T, hN, hC⟩ hE
  exact ⟨action hU hN hC hE, selfMap_eq_pairedOp R p c⟩

/-! ## Consequences of the action -/

/-- Each paired operator is a linear bijection, with inverse the operator of the inverse. -/
theorem pairedOp_bijective (hU : R.NormalizedUnit p c) {T : R.Translates p c}
    (hN : T.Natural) (hC : T.Composes) (hE : R.ExtensionMultiplicative p c)
    (h : p.Normalizer) : Function.Bijective (R.pairedOp p c h) := by
  let ρ := action hU hN hC hE
  have hl : ρ h⁻¹ * ρ h = 1 :=
    (map_mul ρ h⁻¹ h).symm.trans ((congrArg ρ (inv_mul_cancel h)).trans (map_one ρ))
  have hr : ρ h * ρ h⁻¹ = 1 :=
    (map_mul ρ h h⁻¹).symm.trans ((congrArg ρ (mul_inv_cancel h)).trans (map_one ρ))
  have hl' : Function.LeftInverse (ρ h⁻¹) (ρ h) := fun f => LinearMap.congr_fun hl f
  have hr' : Function.RightInverse (ρ h⁻¹) (ρ h) := fun f => LinearMap.congr_fun hr f
  exact ⟨hl'.injective, hr'.surjective⟩

/-- Each paired normalized self-intertwiner of a word is a linear bijection. -/
theorem selfMap_bijective (hU : R.NormalizedUnit p c) {T : R.Translates p c}
    (hN : T.Natural) (hC : T.Composes) (hE : R.ExtensionMultiplicative p c)
    (u : p.Word) : Function.Bijective (R.selfMap p u c) :=
  pairedOp_bijective hU hN hC hE (p.word u)

/-- Each normalized operator `R_P(w, π) : I_P(π) → I_P(wπ)` is a linear bijection. -/
theorem normalized_bijective (hU : R.NormalizedUnit p c) {T : R.Translates p c}
    (hN : T.Natural) (hC : T.Composes) (hE : R.ExtensionMultiplicative p c)
    (w : p.Weyl) : Function.Bijective (R.normalized p w c) := by
  have hP : Function.Bijective (R.pairedOp p c (1, w)) := pairedOp_bijective hU hN hC hE (1, w)
  let E := R.extension p w (Multiplicative.toAdd (1 : Multiplicative (B.P p.residual).family.Full)) c
  have hF : Function.Injective (ParabolicModel.inflate (A := R.model p) E.toIntertwiningMap) := by
    intro f f' hff
    refine Subtype.ext (Subtype.ext (funext fun g => ?_))
    have hg : E.toLinearEquiv (f.1.1 g) = E.toLinearEquiv (f'.1.1 g) :=
      congrArg (fun y => y.1.1 g) hff
    exact E.toLinearEquiv.injective hg
  have hP' : Function.Bijective
      (ParabolicModel.inflate (A := R.model p) E.toIntertwiningMap ∘ R.normalized p w c) := hP
  exact ⟨hP'.1.of_comp, hP'.2.of_comp_left hF⟩

/-- The self-intertwiner of a word whose class is a product is the composite of the
self-intertwiners of the factors. -/
theorem selfMap_mul {T : R.Translates p c} (hN : T.Natural) (hC : T.Composes)
    (hE : R.ExtensionMultiplicative p c) {u u₁ u₂ : p.Word}
    (h : p.word u = p.word u₁ * p.word u₂) :
    (R.selfMap p u c).toLinearMap =
      (R.selfMap p u₁ c).toLinearMap * (R.selfMap p u₂ c).toLinearMap := by
  show R.pairedOp p c (p.word u) = R.pairedOp p c (p.word u₁) * R.pairedOp p c (p.word u₂)
  rw [h]
  exact pairedOp_mul hN hC hE _ _

/-- Each paired normalized self-intertwiner of a word has a positive power equal to the
identity: the order of the class of the word in the finite group `𝒩`. -/
theorem selfMap_pow_orderOf (hU : R.NormalizedUnit p c) {T : R.Translates p c}
    (hN : T.Natural) (hC : T.Composes) (hE : R.ExtensionMultiplicative p c) (u : p.Word) :
    0 < orderOf (p.word u) ∧ (R.selfMap p u c).toLinearMap ^ orderOf (p.word u) = 1 := by
  refine ⟨orderOf_pos _, ?_⟩
  show action hU hN hC hE (p.word u) ^ orderOf (p.word u) = 1
  exact (map_pow (action hU hN hC hE) (p.word u) _).symm.trans
    ((congrArg (action hU hN hC hE) (pow_orderOf_eq_one (p.word u))).trans
      (map_one (action hU hN hC hE)))

theorem exists_selfMap_pow_eq_one (hU : R.NormalizedUnit p c) {T : R.Translates p c}
    (hN : T.Natural) (hC : T.Composes) (hE : R.ExtensionMultiplicative p c) (u : p.Word) :
    ∃ n, 0 < n ∧ (R.selfMap p u c).toLinearMap ^ n = 1 :=
  ⟨_, selfMap_pow_orderOf hU hN hC hE u⟩

end PacketTable.Transfers.Operators
end Langlands.Endoscopy.Classification
