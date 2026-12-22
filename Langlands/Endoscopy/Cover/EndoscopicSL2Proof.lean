import Langlands.Endoscopy.Cover.EndoscopicSL2
import Langlands.Endoscopy.EllipticSL2.SchemeProof

/-! # Computation of the symmetric orbit cover for the elliptic SL₂ datum -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open GroupScheme EllipticSL2 Data.SL2EllipticTorus Parameter LocalDuality
open scoped Classical _root_.CategoryTheory.MonObj

theorem reflection_val (c : ℂˣ) : (reflection c).val = reflMatrix ((c : ℂ) ^ 2) :=
  upper_lower_upper _ c.ne_zero

private theorem reflection_mul (c : ℂˣ) : reflection c * reflection 1 = torus (c ^ 2) := by
  apply Units.ext
  rw [Units.val_mul, reflection_val, reflection_val, Units.val_one, one_pow, torus_val]
  rw [← Units.val_pow_eq_pow_val]
  exact reflMatrix_mul_reflMatrix_one (c ^ 2)

theorem corootWord_eq (a c : ℂˣ) : corootWord a c = torus (c ^ 2) := by
  rw [corootWord, mul_inv_eq_iff_eq_mul]
  apply mul_right_cancel (b := reflection 1)
  rw [reflection_mul, mul_assoc, reflection_mul, ← map_mul, mul_pow, mul_comm]

private theorem degree (a : ℂˣ) (m : ℤ) :
    (∀ c : ℂˣ, corootWord a c = torus (c ^ m)) ↔ m = 2 := by
  constructor
  · intro h
    let c : ℂˣ := Units.mk0 2 (by norm_num)
    have he := h c
    rw [corootWord_eq] at he
    have hx : ((c ^ m : ℂˣ) : ℂ) = ((c ^ 2 : ℂˣ) : ℂ) :=
      congrArg (fun g : ComplexGL 3 => g.val 0 0) he.symm
    rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val] at hx
    apply (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_zpow, c] using hx
  · rintro rfl c
    simpa using corootWord_eq a c

private theorem weyl_reflection : ∃ b : ℂˣ, weyl = reflection b := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq ((1 : ℂ) / 2) (by decide : 0 < 2)
  have hn : c ≠ 0 := by rintro rfl; norm_num at hc
  refine ⟨Units.mk0 c hn, Units.ext ?_⟩
  change weylMatrix = _
  rw [reflection_val, Units.val_mk0, hc, weylMatrix_eq]

private theorem conjugation {W : Type} [Group W] (WE : Subgroup W) (hWE : WE.index = 2)
    (g : ComplexGL 3) (w : W) (hg : (g,w) ∈ endoscopicGroup WE hWE) (a c : ℂˣ) :
    g * corootWord a c * g⁻¹ = if w ∈ WE then corootWord a c else (corootWord a c)⁻¹ := by
  obtain ⟨r, hr⟩ : ∃ r, torus r = g * (weylHom WE hWE w)⁻¹ := hg
  have hs (u : ℂˣ) : torus r * torus u * (torus r)⁻¹ = torus u := by
    rw [← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
  rw [← mul_eq_of_eq_mul_inv hr, corootWord_eq, weylHom_apply]
  split_ifs
  · rw [mul_one, hs]
  · rw [mul_inv_rev, mul_assoc (torus r), ← mul_assoc _ (weyl⁻¹),
      mul_assoc (torus r) _ (weyl⁻¹), weyl_conj_torus, hs, map_inv]

/-- The identification on underlying groups keeps the extension class itself. -/
def orbitEquiv {F : Type} [Field F] (d : F) : orbitPullback d 2 ≃* rootCover d where
  toFun p := ⟨(rationalTorusEquiv d p.val.1, p.val.2), by
    have hp : orbitProjection d p.val.2 = rationalTorusEquiv d p.val.1 ^ (2 : ℤ) := p.property
    change orbitProjection d p.val.2 = rationalTorusEquiv d p.val.1 ^ (2 : ℕ)
    simpa using hp⟩
  invFun p := ⟨((rationalTorusEquiv d).symm p.val.1, p.val.2), by
    change orbitProjection d p.val.2 = rationalTorusEquiv d ((rationalTorusEquiv d).symm _) ^ (2 : ℤ)
    rw [MulEquiv.apply_symm_apply]
    simpa using (show orbitProjection d p.val.2 = p.val.1 ^ 2 from p.property)⟩
  left_inv p := Subtype.ext (Prod.ext (MulEquiv.symm_apply_apply _ _) rfl)
  right_inv p := Subtype.ext (Prod.ext (MulEquiv.apply_symm_apply _ _) rfl)
  map_mul' p r := Subtype.ext (Prod.ext (map_mul (rationalTorusEquiv d) p.val.1 r.val.1) rfl)

theorem orbit : OrbitStatement := by
  intro F K _ _ _ _ _ _ d _ τ W _ _ _ q hq h₂ D WE n emb e s
  have hw : WE.index = 2 := (weilStabilizer_index τ q hq).trans h₂
  have hpow (a : ℂˣ) (m : ℤ) : (∀ c : ℂˣ, corootWord a c = emb (e.symm (c ^ m))) ↔ m = 2 := by
    change (∀ c : ℂˣ, corootWord a c = torus (e (e.symm (c ^ m)))) ↔ _
    simp only [MulEquiv.apply_symm_apply, degree]
  refine ⟨(scheme F d).2.2.1, dualEmbedding_range_datum F (Extension d) K h₂ τ WE hw
    (weilStabilizer_isOpen τ q), ?_, ?_, ?_, hpow, ?_, ?_⟩
  · change emb s.val = sElt
    exact dualEmbedding_quadraticKappa F (Extension d) K h₂ τ
  · obtain ⟨b, hb⟩ := weyl_reflection
    exact ⟨b, fun w => by rw [← hb]; exact weylHom_apply WE hw w⟩
  · intro w v
    rw [map_mul, mul_inv_cancel]
  · intro g w hg a c
    rw [← mem_weilStabilizer τ q w]
    exact conjugation WE hw g w hg a c
  · intro a m hm
    rw [(hpow a m).mp hm]
    exact ⟨orbitEquiv d, fun _ => rfl⟩

end Langlands.Endoscopy.Cover.EndoscopicSL2
