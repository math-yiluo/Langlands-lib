import Langlands.Endoscopy.Real.RealEllipticComplexificationStatement

/-! # Complexification of ordered signed elliptic planes -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticPlanes

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m}

/-- Extend the signed coordinates by their values on the standard basis. -/
private theorem extend_coordinates (e : Chart d s) :
    ∃ F : Space m ℂ →ₗ[ℂ] Pairs m, ∀ (x : Space m ℝ) (i : Half m),
      F (realVector x) i = (e.coord x i, (ellipticSigns m s i).val * star (e.coord x i)) := by
  let f : Space m ℝ →ₗ[ℝ] Pairs m :=
    { toFun := fun x i => (e.coord x i, (ellipticSigns m s i).val * star (e.coord x i))
      map_add' := by
        intro x y
        funext i
        simp [mul_add]
      map_smul' := by
        intro c x
        funext i
        apply Prod.ext <;> simp [Complex.real_smul]
        ring }
  let b := Pi.basisFun ℝ (Index m)
  let F := (Pi.basisFun ℂ (Index m)).constr ℂ (fun j => f (b j))
  have h (x : Space m ℝ) : F (realVector x) = f x := by
    conv_rhs => rw [← b.sum_repr x, map_sum]
    simp only [F, Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
      realVector, Complex.coe_smul, b, Pi.basisFun_repr, map_smul]
  exact ⟨F, fun x i => congrFun (h x) i⟩

private theorem real_decomposition (x : Space m ℂ) :
    ∃ a b : Space m ℝ, x = realVector a + Complex.I • realVector b := by
  refine ⟨fun i => (x i).re, fun i => (x i).im, ?_⟩
  funext i
  change x i = ↑(x i).re + Complex.I * ↑(x i).im
  rw [mul_comm, Complex.re_add_im]

variable {e : Chart d s} {F : Space m ℂ →ₗ[ℂ] Pairs m}

private theorem extend_conjugation
    (h : ∀ (x : Space m ℝ) (i : Half m), F (realVector x) i =
      (e.coord x i, (ellipticSigns m s i).val * star (e.coord x i)))
    (x : Space m ℂ) : F (star x) = descent s (F x) := by
  obtain ⟨a, b, rfl⟩ := real_decomposition x
  have hr (y : Space m ℝ) : star (realVector y) = realVector y := by
    funext i
    simp [realVector]
  rw [star_add, star_smul, hr, hr, map_add, map_add, map_smul, map_smul]
  funext i
  rcases Int.units_eq_one_or (s i) with hs | hs <;>
    apply Prod.ext <;> simp [descent, h, ellipticSigns, hs] <;> ring

private theorem cross_real
    (h : ∀ (x : Space m ℝ) (i : Half m), F (realVector x) i =
      (e.coord x i, (ellipticSigns m s i).val * star (e.coord x i)))
    (x y : Space m ℝ) : cross (F (realVector x)) (F (realVector y)) =
      pairing m (complexUnit d) (realVector x) (realVector y) := by
  have hp : pairing m (complexUnit d) (realVector x) (realVector y) =
      Complex.ofReal (pairing m d x y) := by
    simp [pairing, realVector, complexUnit]
  rw [hp, ← e.isometry, signed, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h, h]
  let z := e.coord x i * star (e.coord y i)
  calc
    _ = (ellipticSigns m s i).val * (z + star z) := by
      simp only [z, star_mul, star_star]
      ring
    _ = _ := by
      change ((s i : ℤ) : ℂ) * (z + star z) = Complex.ofReal (2 * ((s i : ℤ) : ℝ) * z.re)
      rw [Complex.star_def, Complex.add_conj]
      simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
      ring

private theorem cross_isometry
    (h : ∀ a b : Space m ℝ, cross (F (realVector a)) (F (realVector b)) =
      pairing m (complexUnit d) (realVector a) (realVector b))
    (x y : Space m ℂ) : cross (F x) (F y) = pairing m (complexUnit d) x y := by
  let B := form m (complexUnit d)
  have hlin (u v w : Pairs m) :
      cross (u + Complex.I • v) w = cross u w + Complex.I * cross v w := by
    rw [cross, cross, cross, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have extend (w : Space m ℂ)
      (hw : ∀ a, cross (F (realVector a)) (F w) = B (realVector a) w)
      (z : Space m ℂ) : cross (F z) (F w) = B z w := by
    obtain ⟨a, b, rfl⟩ := real_decomposition z
    rw [map_add, map_smul, hlin, hw, hw, B.map_add_left, B.map_smul_left]
  have hcross (u v : Pairs m) : cross u v = cross v u := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hB (u v) : B u v = B v u := by
    simpa only [Units.val_one, Int.cast_one, one_mul] using! B.conj_swap v u
  apply extend y _ x
  intro a
  rw [hcross, hB]
  exact extend (realVector a) (fun b => h b a) y

/-- Every signed real plane chart extends to a complex isometry in isotropic
coordinates intertwining conjugation with the signed exchange of each pair. -/
theorem realEllipticComplexification : RealEllipticComplexificationStatement := by
  intro m d s e
  obtain ⟨F, h⟩ := extend_coordinates e
  have hiso := cross_isometry (cross_real h)
  have hi : Function.Injective F := by
    intro x y hxy
    apply (form_nondegenerate m (complexUnit d)).ext_left
    intro z
    change pairing m (complexUnit d) x z = pairing m (complexUnit d) y z
    rw [← hiso, ← hiso, hxy]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := F) (torusPairs m).finrank_eq).mp hi
  exact ⟨⟨LinearEquiv.ofBijective F ⟨hi, hs⟩, h, hiso, extend_conjugation h⟩⟩

end Langlands.Endoscopy.Real
