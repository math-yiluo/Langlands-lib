import Langlands.Stabilization.Ordinary.Local.InverseWeilFactor
import Mathlib.Tactic.Group

/-! # Inversion of the continuous comparison cocycle -/

namespace Langlands.Stabilization.Ordinary.Local

universe u v w x y

section Lifts

variable {W T H : Type*} [Group W] [CommGroup T] [Group H] [MulDistribMulAction W T]
  (ι : T →* H) (n : W → H)
  (hn : ∀ w t, n w * ι t * (n w)⁻¹ = ι (w • t))

include hn in
private theorem liftProduct (r : W → T) (g h : W) :
    ι (r g) * n g * (ι (r h) * n h) = ι (r g * g • r h) * (n g * n h) := by
  rw [map_mul, ← hn]
  group

include hn in
private theorem sectionError (r : W → T) (ξ : W →* H)
    (hξ : ∀ w, ξ w = ι (r w) * n w) (g h : W) :
    n g * n h * (n (g * h))⁻¹ = ι ((r g * g • r h)⁻¹ * r (g * h)) := by
  have he := map_mul ξ g h
  rw [hξ, hξ, hξ, liftProduct ι n hn] at he
  rw [map_mul, map_inv]
  calc
    _ = (ι (r g * g • r h))⁻¹ * (ι (r g * g • r h) * (n g * n h)) * (n (g * h))⁻¹ := by
      group
    _ = _ := by rw [← he]; group

include hn in
private theorem inverseLift (h2 : ∀ g h, (n g * n h * (n (g * h))⁻¹) ^ 2 = 1)
    (r : W → T) (ξ : W →* H) (hξ : ∀ w, ξ w = ι (r w) * n w) :
    ∃ η : W →* H, ∀ w, η w = ι ((r w)⁻¹) * n w := by
  refine ⟨MonoidHom.mk' (fun w => ι ((r w)⁻¹) * n w) ?_, fun _ => rfl⟩
  intro g h
  have he := sectionError ι n hn r ξ hξ g h
  have hi := inv_eq_of_mul_eq_one_right (show
      n g * n h * (n (g * h))⁻¹ * (n g * n h * (n (g * h))⁻¹) = 1 by
    rw [← pow_two, h2])
  have hd : n g * n h =
      ι ((r g * g • r h) * (r (g * h))⁻¹) * n (g * h) := by
    apply (mul_inv_eq_iff_eq_mul).mp
    rw [← hi, he, ← map_inv, mul_inv, inv_inv]
  rw [liftProduct ι n hn (fun w => (r w)⁻¹), smul_inv', ← mul_inv, hd,
    ← mul_assoc, ← map_mul, inv_mul_cancel_left]

include hn in
private theorem quotientLaw (hi : Function.Injective ι) (r q : W → T) (ξ ξ' : W →* H)
    (hξ : ∀ w, ξ w = ι (r w) * n w) (hξ' : ∀ w, ξ' w = ι (q w) * n w) (g h : W) :
    q (g * h) * (r (g * h))⁻¹ = q g * (r g)⁻¹ * g • (q h * (r h)⁻¹) := by
  have he := hi ((sectionError ι n hn q ξ' hξ' g h).symm.trans
    (sectionError ι n hn r ξ hξ g h))
  have e := (inv_mul_eq_iff_eq_mul).mp he
  rw [e, smul_mul', smul_inv', mul_inv]
  calc
    _ = q g * (r g)⁻¹ * (g • q h * (g • r h)⁻¹) * (r (g * h) * (r (g * h))⁻¹) := by
      ac_rfl
    _ = _ := by rw [mul_inv_cancel, mul_one]

end Lifts

theorem inverseWeilFactor : InverseWeilFactorStatement.{u,v,w,x,y} := by
  intro W _ _ T _ _ _ _ H _ ι hi C hC I _ U _ v χ D D' s s' hs hs' r hr hr'
    n n' z b hb hn h2 eb ez ξ ξ' hξ hξ'
  have rinv (E : I → ℂˣ →* T) (t : W → T) (ht : ∀ w, t w ^ 2 = 1) (w : W) :
      r E t χ⁻¹ w = (r E t χ w)⁻¹ := by
    have he : (t w)⁻¹ = t w := inv_eq_of_mul_eq_one_right (by rw [← pow_two, ht])
    simp only [r, Pi.inv_apply, MonoidHom.inv_apply, map_inv, Finset.prod_inv_distrib, mul_inv, he]
  let p := r D s χ
  let q := fun w => r D' s' χ w * b w
  have en (w : W) : n' w = ι (b w) * n w := (mul_inv_eq_iff_eq_mul.mp (eb w).symm)
  have hq (w : W) : ξ' w = ι (q w) * n w := by
    rw [hξ', en, ← mul_assoc, ← map_mul]
  have hc : (fun w => q w * (p w)⁻¹) ∈ C :=
    (hC _).2 ⟨(hr'.mul hb).mul hr.inv, quotientLaw ι n hn hi p q ξ ξ' hξ hq⟩
  let a : C := ⟨_, hc⟩
  obtain ⟨η, hη⟩ := inverseLift ι n hn h2 p ξ hξ
  obtain ⟨η', hη'⟩ := inverseLift ι n hn h2 q ξ' hq
  refine ⟨η, η', a, a⁻¹, ?_, ?_, ?_, ?_, rfl, fun δ => map_inv δ a⟩
  · intro w
    rw [rinv D s hs, hη]
  · intro w
    rw [hη', rinv D' s' hs', en, ez, ← map_pow, ← map_inv, ← mul_assoc,
      ← map_mul, ← map_mul]
    congr 2
    dsimp only [q]
    rw [mul_inv, mul_comm ((b w ^ 2)⁻¹)]
    group
  · intro w
    change ξ' w = ι (q w * (p w)⁻¹) * ξ w
    rw [hq, hξ, ← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
  · intro w
    change η' w = ι ((q w * (p w)⁻¹)⁻¹) * η w
    rw [hη', hη, ← mul_assoc, ← map_mul, ← mul_inv, mul_assoc (q w), inv_mul_cancel,
      mul_one]

end Langlands.Stabilization.Ordinary.Local
