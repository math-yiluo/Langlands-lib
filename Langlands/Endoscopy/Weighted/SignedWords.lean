import Langlands.Endoscopy.Weighted.SignedModel
import Langlands.Endoscopy.Weighted.PinnedNormalizers

/-! # Signed cycles from two families of pinning words -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal

variable {H Γ : Type} [Group H] [Group Γ]
  {I K U V : Type*} [CommGroup K] [CommGroup U] [CommGroup V] [Fintype I]
  {s : RootSigns H I} {C : TorusComplex H U V} {a : H →* MulAut K}
  (r : s.Coordinates a C)

namespace RootSigns.Coordinates

/-- Evaluate a row of scalars on the roots inverted at both steps. -/
def doubleProduct (h k : H) (t : I → K) : U :=
  ∏ i, if s.neg h i && s.neg k (s.back h i) then r.coroot i (t i) else 1

theorem inversion_killed (h : H) (t : I → K) : C.d (r.inversion h t) = 1 := by
  simp [inversion, map_prod, apply_ite C.d, r.killed]

variable (v : V) (f : I → K → K) (A B : I → K)

/-- The two word defects and the point coordinate cancel the defect
of the inversion product on the original torus. -/
theorem inversion_double (h k : H) (hv : ∀ i, r.root i (C.act₁ h v) = r.root i v)
    (he : ∀ i z, a h (f (s.back h i) z) = f i (a h z))
    (hf : ∀ i, f i (r.root i v) / f i (r.root i v)⁻¹ * (A i / B i) = r.root i v) :
    let t := fun i => f i (r.root i v)
    r.inversion h t * C.act₀ h (r.inversion k t) *
      (r.doubleProduct h k A / r.doubleProduct h k B) * r.cancelled v h k =
        r.inversion (h * k) t := by
  dsimp only [doubleProduct, cancelled, inversion, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_prod, ← Equiv.prod_comp (s.back h) (fun i =>
    C.act₀ h (if s.neg k i then r.coroot i (f i (r.root i v)) else 1)),
    ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [apply_ite (C.act₀ h),map_one,r.coroot_eq,he,s.mul]
  have hroot := (r.root_eq h i v).symm.trans (hv i)
  change _ = if xor (s.neg h i) (s.neg k (s.back h i)) then _ else _
  cases hh : s.neg h i
  · simp [hh] at hroot
    simp [hroot]
  · simp [hh, inv_eq_iff_eq_inv] at hroot
    cases hk : s.neg k (s.back h i)
    · simp
    · simp only [hroot, Bool.true_and, ite_true, Bool.xor_self, Bool.false_eq_true, ite_false]
      have ht := congrArg (r.coroot i) (hf i)
      rw [map_mul,map_div,map_div,div_eq_mul_inv] at ht
      rw [ht,mul_inv_cancel]

end RootSigns.Coordinates

namespace WeylCup.SignedAction
variable (P : SignedAction Γ s) {J : Type*} [Group J] [MulDistribMulAction H J]

/-- The defects of two words written on the left of their product.
The second defect is transported to the first torus by `g`. -/
structure Words (j : U →* J) (n m : H → J) (g : J) (v : V) (A B : I → K) where
  inj : Function.Injective j
  act : ∀ h u, j (C.act₀ h u) = n h * h • j u * (n h)⁻¹
  y : H → U
  ratio : ∀ h, j (y h) = normalizerRatio h (n h) (m h) g
  point : ∀ h, C.d (y h) = v⁻¹ * C.act₁ h v
  first : ∀ h k, k ∈ P.generators →
    n h * h • n k = j (r.doubleProduct h k A) * n (h * k)
  second : ∀ h k, k ∈ P.generators →
    m h * h • m k = g⁻¹ * j (r.doubleProduct h k B) * g * m (h * k)

namespace Words
variable {P r} {j : U →* J} {n m : H → J} {g : J} {v : V} {A B : I → K}
  (w : P.Words r j n m g v A B)

theorem ratio_mul (h k : H) (hk : k ∈ P.generators) :
    w.y h * C.act₀ h (w.y k) =
      w.y (h * k) * (r.doubleProduct h k A / r.doubleProduct h k B) := by
  apply w.inj
  rw [mul_comm (w.y h), mul_comm (w.y (h * k)), div_eq_mul_inv, mul_assoc,
    mul_comm (r.doubleProduct h k B)⁻¹]
  simp only [map_mul, map_inv, w.act, w.ratio, normalizerRatio, smul_mul', smul_inv', mul_smul]
  have ha := w.first h k hk
  have hb := w.second h k hk
  have ha' : n (h * k) = (j (r.doubleProduct h k A))⁻¹ * (n h * h • n k) := by
    rw [ha, inv_mul_cancel_left]
  have hb' : m (h * k) = (g⁻¹ * j (r.doubleProduct h k B) * g)⁻¹ * (m h * h • m k) := by
    rw [hb, inv_mul_cancel_left]
  rw [ha',hb']
  group

variable (f : I → K → K)
  (he : ∀ h i z, a h (f (s.back h i) z) = f i (a h z))
  (hf : ∀ i, f i (r.root i v) / f i (r.root i v)⁻¹ * (A i / B i) = r.root i v)

def corrected (h : H) : U := r.inversion h (fun i => f i (r.root i v)) * w.y h

theorem corrected_point (h : H) : C.d (w.corrected f h) = v⁻¹ * C.act₁ h v := by
  rw [corrected,map_mul,r.inversion_killed,one_mul,w.point]

include he hf in
theorem corrected_mul (h k : H) (hk : k ∈ P.generators) :
    w.corrected f (h * k) =
      w.corrected f h * (C.act₀ h (w.corrected f k) * r.cancelled v h k) := by
  have hv (i : I) : r.root i (C.act₁ h v) = r.root i v := by
    have heq := r.kills i (w.y h)
    rw [w.point,map_mul,map_inv,inv_mul_eq_one] at heq
    exact heq.symm
  unfold corrected
  rw [map_mul, ← r.inversion_double v f A B h k hv (he h) hf, ← mul_assoc,
    mul_right_comm _ (r.cancelled v h k), mul_assoc _ (r.doubleProduct h k A / _),
    mul_comm (r.doubleProduct h k A / _), ← w.ratio_mul h k hk]
  ac_rfl

/-- The input to the common signed model with its original cochain
computed from the normalizer ratio and the inversion arguments. -/
def input (h₁ : ∀ h i z, a h (f (s.back h i) z) = f i (a h z))
    (h₂ : ∀ i, f i (r.root i v) / f i (r.root i v)⁻¹ * (A i / B i) = r.root i v)
    (hr : C.regular (w.corrected f)) : P.Input r where
  x := w.corrected f
  point := v
  regular := hr
  base h γ := by
    rw [w.corrected_mul f h₁ h₂ h _ (Or.inl ⟨γ,rfl⟩), r.cancelled_none _ _ _ (P.preserves γ),
      mul_one]
  simple h b := w.corrected_mul f h₁ h₂ h _ (Or.inr ⟨b,rfl⟩)
  d_base γ := w.corrected_point f _
  d_simple b := w.corrected_point f _

end Words
end WeylCup.SignedAction
end Langlands.Endoscopy.Weighted
