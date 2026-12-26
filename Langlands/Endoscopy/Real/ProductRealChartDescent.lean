import Langlands.Endoscopy.Real.RealEllipticRationalWeylStatement

/-! # Descent of complex plane charts with a toral cocycle -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.EllipticPlanes

open EvenOrthogonal EllipticCohomology

variable {m : ℕ} {d : ℝˣ} {s r : PairSigns m} {e : Chart d s}
    {E : ComplexChart e} {g : full m (complexUnit d)} {a : Points m}

/-- Taking first coordinates of the isotropic pairs on real vectors. -/
def firstCoordinates (D : Space m ℂ ≃ₗ[ℂ] Pairs m) : Space m ℝ →ₗ[ℝ] Planes m where
  toFun x i := (D (realVector x) i).1
  map_add' x y := by
    have h : realVector (x + y) = realVector x + realVector y := by funext i; simp [realVector]
    simp only [h,map_add,Pi.add_apply,Prod.fst_add]
    rfl
  map_smul' c x := by
    have h : realVector (c • x) = (c : ℂ) • realVector x := by funext i; simp [realVector]
    funext i
    change (D (realVector (c • x)) i).1 = c • (D (realVector x) i).1
    rw [h,map_smul,Complex.real_smul]
    rfl

private theorem real_pairs (D : Space m ℂ ≃ₗ[ℂ] Pairs m)
    (h : ∀ x, D (star x) = descent r (D x)) (x : Space m ℝ) (i : Half m) :
    D (realVector x) i = (firstCoordinates D x i,
      (ellipticSigns m r i).val * star (firstCoordinates D x i)) := by
  have hx := h (realVector x)
  rw [star_realVector] at hx
  have hy := congrArg Prod.snd (congrFun hx i)
  exact Prod.ext rfl hy

private theorem signed_of_pairs (D : Space m ℂ ≃ₗ[ℂ] Pairs m)
    (h : ∀ x, D (star x) = descent r (D x)) (x y : Space m ℝ) :
    (signed r (firstCoordinates D x) (firstCoordinates D y) : ℂ) =
      cross (D (realVector x)) (D (realVector y)) := by
  rw [signed,Complex.ofReal_sum,cross]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_pairs D h x,real_pairs D h y]
  let b := firstCoordinates D x i * star (firstCoordinates D y i)
  change Complex.ofReal (2 * ((r i : ℤ) : ℝ) * b.re) = _
  calc
    _ = ((r i : ℤ) : ℂ) * (b + star b) := by
      rw [Complex.star_def,Complex.add_conj]
      simp only [Complex.ofReal_mul,Complex.ofReal_intCast]
      ring
    _ = _ := by
      change (ellipticSigns m r i).val * (b + star b) = _
      simp only [b,star_mul,star_star]
      ring

namespace ComplexChart

/-- A sign-valued relative cocycle is exactly the condition that a complex
isometry be the marked transition to a real chart with the prescribed signs. -/
theorem hasCocycle_sign_iff : E.HasCocycle g (ellipticSigns m (r / s)) ↔
    ∃ (f : Chart d r) (B : ComplexChart f), E.transition B = g := by
  refine ⟨fun hg => ?_, ?_⟩
  · let D := g.val.symm.trans E.coord
    have hD (x : Space m ℂ) : D (star x) = descent r (D x) := by
      obtain ⟨y,rfl⟩ := g.val.surjective x
      change E.coord (g.val.symm (star (g.val y))) = descent r (E.coord (g.val.symm (g.val y)))
      rw [hg,g.val.symm_apply_apply,g.val.symm_apply_apply,E.rotate_apply,E.conjugation,
        ← descent_relative]
    have hi : Function.Injective (firstCoordinates D) := by
      intro x y hxy
      apply realVector_injective
      apply D.injective
      funext i
      rw [real_pairs D hD x,real_pairs D hD y,hxy]
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := firstCoordinates D) e.coord.finrank_eq).mp hi
    have hiso (x y : Space m ℂ) : cross (D x) (D y) = EvenOrthogonal.pairing m (complexUnit d) x y := by
      change cross (E.coord (g.val.symm x)) (E.coord (g.val.symm y)) = _
      rw [E.isometry]
      exact (g⁻¹).property x y
    let f : Chart d r := ⟨LinearEquiv.ofBijective (firstCoordinates D) ⟨hi,hs⟩, by
      intro x y
      apply Complex.ofReal_injective
      exact (signed_of_pairs D hD x y).trans ((hiso _ _).trans (pairing_realVector x y))⟩
    let B : ComplexChart f := ⟨D,real_pairs D hD,hiso,hD⟩
    refine ⟨f,B,Subtype.ext (LinearEquiv.ext fun x => B.coord.injective ?_)⟩
    rw [transition_apply]
    exact (congrArg E.coord (g.val.symm_apply_apply x)).symm
  · rintro ⟨f,B,rfl⟩
    exact E.transition_cocycle B

theorem HasCocycle.cycle (h : E.HasCocycle g a) : a * sigma m a = 1 := by
  apply E.rotate_injective
  rw [map_mul,map_one]
  refine Subtype.ext (LinearEquiv.ext fun x => g.val.injective ?_)
  have he := congrArg star (h x)
  rw [star_star,h,E.rotate_conjugation,star_star] at he
  exact he.symm

/-- A toral cocycle can be normalized to a sign in each plane by multiplying
the isometry on the right by a rotation. -/
theorem HasCocycle.transition (h : E.HasCocycle g a) :
    ∃ (u : Points m) (r : PairSigns m) (f : Chart d r) (B : ComplexChart f),
      E.transition B = g * E.rotate u := by
  choose u hu using fun i => CompactBinary.complex_square (a i)
  have hz : (a * (sigma m u / u))⁻¹ = a * (sigma m u / u) := by
    funext i
    have hi := congrFun h.cycle i
    change a i * (star (a i))⁻¹ = 1 at hi
    rw [mul_inv_eq_one] at hi
    change (a i * ((star (u i))⁻¹ / u i))⁻¹ = a i * ((star (u i))⁻¹ / u i)
    rw [div_eq_mul_inv, ← mul_inv_rev, ← div_eq_mul_inv,
      inv_eq_iff_mul_eq_one, div_mul_div_comm, div_eq_one, mul_mul_mul_comm (u i),
      ← star_mul,hu,← hi]
  obtain ⟨b,hb,_⟩ := (ellipticSigns_range _).mp hz
  refine ⟨u,b*s,hasCocycle_sign_iff.mp ?_⟩
  rw [mul_div_cancel_right,hb]
  exact E.cocycle_mul h u

end ComplexChart
end Langlands.Endoscopy.Real.EllipticPlanes
