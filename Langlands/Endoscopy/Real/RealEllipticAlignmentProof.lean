import Langlands.Endoscopy.Real.RealEllipticAlignmentStatement

/-! # Recovering real plane coordinates from a signed frame -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticPlanes EllipticFiltration EllipticCorner EllipticToral
  EllipticKernel EllipticFrame EllipticDenominator
open _root_.Matrix

namespace EllipticAlignment

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m} {r : ℂ} {Q : Mat m}

/-- Pairing with a column of the isometry reads off the opposite coordinate. -/
private theorem read_coordinate (hQ : EllipticFiltration.Isometry Q) (v : Space m ℂ)
    (i : Index m) : ∑ j, Q j i * (Q *ᵥ v) j.swap = v i.swap := by
  simp only [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, hQ _ _, ite_mul]

private theorem frame_injective (hQ : EllipticFiltration.Isometry Q) :
    Function.Injective (fun v : Space m ℂ => Q *ᵥ v) := by
  intro v w h
  change Q *ᵥ v = Q *ᵥ w at h
  funext i
  have he := read_coordinate hQ v i.swap
  rw [h, read_coordinate hQ] at he
  simpa using he.symm

private theorem paired_form (hQ : EllipticFiltration.Isometry Q) (x y : Pairs m) :
    ∑ i, (Q *ᵥ axes m x) i * (Q *ᵥ axes m y) i.swap = cross x y := by
  rw [cross_axes]
  simp only [← read_coordinate hQ (axes m y)]
  simp only [mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (Q j i), mul_assoc]

/-- The split change of basis followed by inverse frame coordinates. -/
private theorem solve_frame (hr : r ^ 2 = d.val) (hQ : EllipticFiltration.Isometry Q) :
    ∃ F : Space m ℂ ≃ₗ[ℂ] Pairs m, ∀ x, Q *ᵥ axes m (F x) = changeBasis m r *ᵥ x := by
  have hc : Function.Injective (toLin' (changeBasis m r)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change changeBasis m r *ᵥ x = 0 at hx
    apply form_nondegenerate m (complexUnit d) x
    intro y
    change pairing m (complexUnit d) x y = 0
    rw [← change_pair hr, hx]
    simp
  let C := LinearEquiv.ofInjectiveEndo (toLin' (changeBasis m r)) hc
  let A := LinearEquiv.ofInjectiveEndo (toLin' Q) (frame_injective hQ)
  refine ⟨(C.trans A.symm).trans (axes m).symm, fun x => ?_⟩
  change A (axes m ((axes m).symm (A.symm (C x)))) = C x
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private theorem columns_descent (hc : Columns s Q) (x : Pairs m) (j : Index m) :
    (Q *ᵥ axes m (descent s x)) j = star ((Q *ᵥ axes m x) (realIndex m j)) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, star_add, star_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc j i, hc (realIndex m j) i, twice_real]
  have hl (z : Pairs m) : axes m z (.inl i) = (z i).1 := rfl
  have hr (z : Pairs m) : axes m z (.inr i) = (z i).2 := rfl
  rcases Int.units_eq_one_or (s i) with hs | hs <;>
    simp [hl, hr, descent, ellipticSigns, hs] <;> ring

private theorem change_reflect (r : ℂ) (x : Space m ℂ) (j : Index m) :
    (changeBasis m r *ᵥ reflect m ℂ x) j = (changeBasis m r *ᵥ x) (flip m j) := by
  have hx := change r x
  have hy := change r (reflect m ℂ x)
  rcases j with (_ | i) | (_ | i) <;>
    simp [EllipticKernel.flip, Equiv.swap_apply_def, hx.1, hx.2.1, hy.1, hy.2.1,
      (hx.2.2 _).1, (hx.2.2 _).2, (hy.2.2 _).1, (hy.2.2 _).2] <;>
    simp [reflect, sub_eq_add_neg]

private theorem frame_reflect (hf : ∀ i j, Q (flip m i) (flip m j) = Q i j)
    (x : Pairs m) (j : Index m) :
    (Q *ᵥ axes m (lastSwap m x)) j = (Q *ᵥ axes m x) (flip m j) := by
  rw [mulVec, dotProduct, mulVec, dotProduct, ← Equiv.sum_comp (flip m)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : axes m (lastSwap m x) (flip m i) = axes m x i := by
    rcases i with (_ | i) | (_ | i) <;> simp [EllipticKernel.flip, Equiv.swap_apply_def] <;> rfl
  rw [he, ← hf j (flip m i)]
  simp [EllipticKernel.flip]

/-- Restrict to the real subspace by keeping the first coordinate of each pair. -/
private theorem restrict_chart (F : Space m ℂ ≃ₗ[ℂ] Pairs m)
    (hp : ∀ x y, cross (F x) (F y) = pairing m (complexUnit d) x y)
    (hs : ∀ x, F (star x) = descent s (F x)) :
    ∃ (e : Chart d s) (E : ComplexChart e), E.coord = F := by
  let f : Space m ℝ →ₗ[ℝ] Planes m :=
    { toFun := fun x i => (F (realVector x) i).1
      map_add' := by
        intro x y
        have he : realVector (x + y) = realVector x + realVector y := by
          funext j
          simp [realVector]
        rw [he, map_add]
        rfl
      map_smul' := by
        intro a x
        have he : realVector (a • x) = (a : ℂ) • realVector x := by
          funext j
          simp [realVector]
        rw [he, map_smul]
        funext i
        simp [Complex.real_smul] }
  have hreal (x : Space m ℝ) (i : Half m) :
      F (realVector x) i = (f x i, (ellipticSigns m s i).val * star (f x i)) := by
    have h := hs (realVector x)
    rw [show star (realVector x) = realVector x by funext j; simp [realVector]] at h
    have hi := congrArg Prod.snd (congrFun h i)
    exact Prod.ext rfl hi
  have hinj : Function.Injective f := by
    intro x y hxy
    have he : realVector x = realVector y := by
      apply F.injective
      funext i
      rw [hreal, hreal, hxy]
    exact funext fun i => Complex.ofReal_injective (congrFun he i)
  have hdim : Module.finrank ℝ (Space m ℝ) = Module.finrank ℝ (Planes m) := by
    simp [Space, Index, Planes, Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_two]
  have hiso (x y : Space m ℝ) : signed s (f x) (f y) = pairing m d x y := by
    apply Complex.ofReal_injective
    have hpair : pairing m (complexUnit d) (realVector x) (realVector y) =
        Complex.ofReal (pairing m d x y) := by simp [pairing, realVector, complexUnit]
    rw [← hpair, ← hp, signed, Complex.ofReal_sum, cross]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hreal, hreal]
    let z := f x i * star (f y i)
    calc
      _ = ((s i : ℤ) : ℂ) * (z + star z) := by
        change Complex.ofReal (2 * ((s i : ℤ) : ℝ) * z.re) = _
        rw [Complex.star_def, Complex.add_conj]
        simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
        ring
      _ = _ := by
        have hsign : (ellipticSigns m s i).val = ((s i : ℤ) : ℂ) := rfl
        simp only [z, star_mul, star_star, hsign]
        ring
  let e : Chart d s := ⟨LinearEquiv.ofInjectiveOfFinrankEq f hinj hdim, hiso⟩
  exact ⟨e, ⟨F, hreal, hp, hs⟩, rfl⟩

end EllipticAlignment

open EllipticAlignment

/-- A signed isometric frame commuting with the last exchange recovers a chart
whose mirror is the prescribed reflection of the ambient space. -/
theorem realEllipticAlignment : RealEllipticAlignmentStatement := by
  intro m d s r Q hr hconj hQ hc hf
  obtain ⟨F, hF⟩ := solve_frame hr hQ
  have hinj : Function.Injective (fun z : Pairs m => Q *ᵥ axes m z) :=
    (frame_injective hQ).comp (axes m).injective
  have hp (x y) : cross (F x) (F y) = pairing m (complexUnit d) x y := by
    rw [← paired_form hQ, hF, hF, change_pair hr]
  have hs (x) : F (star x) = descent s (F x) := by
    apply hinj
    funext j
    dsimp only
    rw [hF, EllipticFrame.conjugate hconj, columns_descent hc, hF]
  obtain ⟨e, E, hE⟩ := restrict_chart F hp hs
  refine ⟨e, E, ?_, ?_⟩
  · ext j i
    rw [column, hE, ← hF, F.apply_symm_apply]
    change (Q *ᵥ axes m ((axes m).symm (Pi.single i 1))) j = _
    rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_single_one]
    rfl
  · apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply E.coord.injective
    rw [E.mirror_apply, hE]
    apply hinj
    funext j
    change (Q *ᵥ axes m (lastSwap m (F x))) j = (Q *ᵥ axes m (F (reflect m ℂ x))) j
    rw [frame_reflect hf, hF, hF, change_reflect]

end Langlands.Endoscopy.Real
