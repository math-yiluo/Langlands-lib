import Langlands.Endoscopy.Weighted.SignedReorientation
import Langlands.Endoscopy.Weighted.SignedWords

/-! # Change of positive representatives on a corrected cochain -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.RootSigns
open Principal WeylCup

variable {G I K U V : Type*} [Group G] [CommGroup K] [CommGroup U] [CommGroup V]
  {C : TorusComplex G U V} {a : G →* MulAut K} {s : RootSigns G I}

/-- Residual change of the word ratio at a direction. The two flags refer
to the output and its preimage, and `n` is the original inversion sign. -/
def changeLabel (b c n : Bool) (d : K) : K :=
  if b then (if c then 1 else if n then d⁻¹ else 1)
  else (if c then (if n then 1 else d) else 1)

private theorem scalar_change (b c n : Bool) (F H z d : K) (hf : F / H * d = z) :
    let m := xor b (xor n c)
    (if n then F else 1) * (if b then (if n then z⁻¹ else 1) else 1) *
      ((if b then H else 1)⁻¹ *
        ((if c then (if n then F⁻¹ else H) else 1) *
          (if m then (if b then (if c then (if n then z else z⁻¹) else 1)⁻¹
            else (if c then (if n then z else z⁻¹) else 1)) else 1)⁻¹)) =
      (if m then (if b then H⁻¹ else F) else 1) * changeLabel b c n d := by
  subst z
  cases b <;> cases c <;> cases n <;>
    simp [changeLabel] <;> apply Additive.ofMul.injective <;>
    simp only [ofMul_div, ofMul_mul, ofMul_inv] <;> abel

namespace Coordinates
variable [Fintype I] (r : s.Coordinates a C) (b : I → Bool) (v : V) (f : I → K → K) (d : I → K)

/-- Evaluate the residual labels by the original coroots. -/
def wordChange (g : G) : U :=
  ∏ i, r.coroot i (changeLabel (b i) (b (s.back g i)) (s.neg g i) (d i))

/-- The boundary on the new complex uses the old arguments on the
opposite roots, and restores the auxiliary point to the identity. -/
def changeShift : U × (I → K) :=
  (r.changeProduct b (fun i => f i (r.root i v)⁻¹), (r.changeValues b v)⁻¹)

private theorem change_base (g : G) (hv : ∀ i, r.root i (C.act₁ g v) = r.root i v)
    (he : ∀ i z, a g (f (s.back g i) z) = f i (a g z))
    (hf : ∀ i, f i (r.root i v) / f i (r.root i v)⁻¹ * d i = r.root i v) :
    r.inversion g (fun i => f i (r.root i v)) * r.changeProduct b (r.right g v) *
      ((r.changeShift b v f).1⁻¹ * (C.act₀ g (r.changeShift b v f).1 *
        (r.reorient b).left g (r.changeShift b v f).2)) =
      (r.reorient b).inversion g (fun i => f i ((r.reorient b).root i v)) *
        r.wordChange b d g := by
  simp only [changeShift,changeProduct,left,inversion,right,wordChange,MonoidHom.inv_apply,
    MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MonoidHom.coe_mk,OneHom.coe_mk,
    map_prod,← Finset.prod_inv_distrib]
  rw [← Equiv.prod_comp (s.back g) (fun i => C.act₀ g
    (if b i then r.coroot i (f i (r.root i v)⁻¹) else 1))]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [apply_ite (C.act₀ g),map_one,r.coroot_eq,he,map_inv,hv]
  have hroot := (r.root_eq g i v).symm.trans (hv i)
  have hval : a g (r.root (s.back g i) v) =
      if s.neg g i then (r.root i v)⁻¹ else r.root i v := by
    cases h : s.neg g i <;> simpa [h,inv_eq_iff_eq_inv] using hroot
  have ht := scalar_change (b i) (b (s.back g i)) (s.neg g i) _ _ _ _
    (show r.coroot i (f i (r.root i v)) / r.coroot i (f i (r.root i v)⁻¹) *
      r.coroot i (d i) = r.coroot i (r.root i v) by rw [← map_div,← map_mul,hf])
  simp only [act_apply,reorient_back,Pi.inv_apply,map_inv,changeValues,MonoidHom.coe_mk,
    OneHom.coe_mk,apply_ite (a g),map_one,hval,reorient_neg]
  rcases Bool.eq_false_or_eq_true (b i) with h|h <;>
    rcases Bool.eq_false_or_eq_true (b (s.back g i)) with k|k <;>
    rcases Bool.eq_false_or_eq_true (s.neg g i) with m|m <;>
    simp [h,k,m,reorient,changeLabel] at ht ⊢ <;> exact ht

private theorem change_aux (g : G) (hv : ∀ i, r.root i (C.act₁ g v) = r.root i v) :
    r.right g v * ((r.changeShift b v f).2⁻¹ * s.act a g (r.changeShift b v f).2) =
      (r.reorient b).right g v := by
  have he := congrArg Prod.snd ((r.change b).eq₁ g (v,1))
  change s.act a g 1 * r.right g v * r.changeValues b (C.act₁ g v) =
    s.act a g (1 * r.changeValues b v) * (r.reorient b).right g v at he
  have hv' : r.changeValues b (C.act₁ g v) = r.changeValues b v := by
    funext i
    simp [changeValues,hv]
  rw [map_one,one_mul,one_mul,hv'] at he
  simp only [changeShift,inv_inv,map_inv,← mul_assoc,he,mul_right_comm _ _ (_⁻¹),mul_inv_cancel,
    one_mul]

/-- Fill the auxiliary coordinates after applying the root arguments to
the original cochain. -/
def correctedFill (y : G → U) :=
  r.common.fill (fun g => r.inversion g (fun i => f i (r.root i v)) * y g) v

/-- Reorientation transports a corrected representative up to an explicit
torus boundary and the residual change of the word ratio. -/
theorem change_corrected (y : G → U)
    (hv : ∀ g i, r.root i (C.act₁ g v) = r.root i v)
    (he : ∀ g i z, a g (f (s.back g i) z) = f i (a g z))
    (hf : ∀ i, f i (r.root i v) / f i (r.root i v)⁻¹ * d i = r.root i v) :
    (r.change b).push (r.correctedFill v f y) *
      (r.reorient b).common.full.boundary (r.changeShift b v f) =
        (r.reorient b).correctedFill v f (fun g => r.wordChange b d g * y g) := by
  apply Prod.ext
  · funext g
    refine Prod.ext ?_ (r.change_aux b v f g (hv g))
    change r.inversion g (fun i => f i (r.root i v)) * y g * r.changeProduct b (r.right g v) *
      ((r.changeShift b v f).1⁻¹ * (C.act₀ g (r.changeShift b v f).1 *
        (r.reorient b).left g (r.changeShift b v f).2)) =
        (r.reorient b).inversion g (fun i => f i ((r.reorient b).root i v)) *
          (r.wordChange b d g * y g)
    rw [← mul_assoc _ (r.wordChange b d g),← r.change_base b v f d g (hv g) (he g) hf]
    ac_rfl
  · change (v,1 * r.changeValues b v) * (C.d (r.changeShift b v f).1,(r.changeShift b v f).2) =
      (v,1)
    have h : C.d (r.changeShift b v f).1 = 1 := by
      simp [changeShift,changeProduct,map_prod,apply_ite C.d,r.killed]
    rw [h]
    simp [changeShift]

end Coordinates
end Langlands.Endoscopy.Weighted.RootSigns

namespace Langlands.Endoscopy.Weighted.WeylCup.SignedAction.Words
open Principal
variable {G Γ : Type} {I K U V J : Type*} [Group G] [CommGroup K] [CommGroup U] [CommGroup V]
  [Group Γ] [Fintype I] [Group J] [MulDistribMulAction G J]
  {C : TorusComplex G U V} {a : G →* MulAut K} {s : RootSigns G I}
  {L : SignedAction Γ s} {r : s.Coordinates a C} {j : U →* J} {n m : G → J}
  {g : J} {v : V} {A B : I → K} (w : L.Words r j n m g v A B)

/-- Apply the boundary formula to the actual input obtained from two
words, with residual labels equal to the quotient of the two signs. -/
theorem change_fill (b : I → Bool) (f : I → K → K)
    (he : ∀ g i z, a g (f (s.back g i) z) = f i (a g z))
    (hf : ∀ i, f i (r.root i v) / f i (r.root i v)⁻¹ * (A i / B i) = r.root i v)
    (hr : C.regular (w.corrected f)) :
    (r.change b).push (w.input f he hf hr).fill *
      (r.reorient b).common.full.boundary (r.changeShift b v f) =
        (r.reorient b).correctedFill v f (fun h => r.wordChange b (A / B) h * w.y h) := by
  refine r.change_corrected b v f (A / B) w.y ?_ he hf
  intro h i
  have e := r.kills i (w.y h)
  rw [w.point,map_mul,map_inv,inv_mul_eq_one] at e
  exact e.symm

end Langlands.Endoscopy.Weighted.WeylCup.SignedAction.Words
