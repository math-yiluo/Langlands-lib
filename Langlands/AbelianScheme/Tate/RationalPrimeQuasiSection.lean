import Langlands.AbelianScheme.Tate.AbelianPrimeAdic

/-! # Rational prime-adic Tate maps of homomorphisms with a quasi-section -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme.Tate.PrimeAdic

universe u

variable {S : Scheme.{u}} (T : Over S) (p : ℕ) [Fact p.Prime] {A B : AbelianScheme S}

/-- The rational prime-adic Tate map of a natural multiple of a homomorphism is the same
multiple of its rational Tate map. -/
theorem rationalMap_nsmul (n : ℕ) (f : A ⟶ B) :
    rationalMap T p (n • f) = n • rationalMap T p f :=
  map_nsmul (AddMonoidHom.mk' (rationalMap T p) (rationalMap_add T p)) n f

/-- If `g ≫ f` is multiplication by a positive integer, then the rational prime-adic Tate
map of `f` is surjective, at every test object. -/
theorem rationalMap_surjective_of_comp_eq_nsmul (f : A ⟶ B) (g : B ⟶ A) {n : ℕ}
    (hn : 0 < n) (hgf : g ≫ f = n • 𝟙 B) :
    Function.Surjective (rationalMap T p f) := by
  intro y
  have hn' : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨rationalMap T p g ((n : ℚ_[p])⁻¹ • y), ?_⟩
  have h := congrArg (fun φ => φ ((n : ℚ_[p])⁻¹ • y))
    ((rationalMap_comp T p g f).symm.trans (congrArg (rationalMap T p) hgf))
  simp only [LinearMap.comp_apply] at h
  rw [h, rationalMap_nsmul, rationalMap_id, LinearMap.smul_apply, LinearMap.id_apply,
    ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, mul_inv_cancel₀ hn', one_smul]

end Langlands.AbelianScheme.Tate.PrimeAdic
