import Langlands.Endoscopy.Real.RealEllipticPinningStatement

/-! # Lifting the two actions from the vector representation -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticSpin EllipticSplitting EllipticWord EllipticPosition
  EllipticFiltration EllipticDescent EllipticToral

universe u

/-- The image of one minus the diagram involution on the spin torus. -/
def RealEllipticKernelStatement : Prop :=
  ∀ (m : ℕ) [NeZero m] (C : Type u) [CommGroup C] (t : X m →* C),
    (∃ d : X m →* C, t * d.comp (diagram m).toMonoidHom = d) ↔
      ∀ i : Fin m, t (Multiplicative.ofAdd (axis (some i))) = 1

namespace EllipticKernel

variable {m : ℕ} [NeZero m]

theorem square_root (x : Point (X m)) : ∃ y : Point (X m), y ^ 2 = x := by
  have h (i : Half m) : ∃ z : ℂˣ, z ^ 2 = x (Multiplicative.ofAdd (coordinate i)) := by
    let w := x (Multiplicative.ofAdd (coordinate i))
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq w.val zero_lt_two
    have hn : z ≠ 0 := fun he => w.ne_zero (hz.symm.trans (by simp [he]))
    exact ⟨Units.mk0 z hn, Units.ext (by simpa using hz)⟩
  choose z hz using h
  refine ⟨∏ i, evaluate (pairing (generator i)) (z i), ?_⟩
  rw [← Finset.prod_pow]
  simp_rw [← map_pow, hz]
  exact point_product x

theorem square_eq {x y : Point (X m)} (h : project x = project y) : x ^ 2 = y ^ 2 := by
  have hh (i : Half m) : x (Multiplicative.ofAdd (axis i)) = y (Multiplicative.ofAdd (axis i)) :=
    congrFun h i
  have he (i : Half m) : (x ^ 2) (Multiplicative.ofAdd (coordinate i)) =
      (y ^ 2) (Multiplicative.ofAdd (coordinate i)) := by
    rw [MonoidHom.pow_apply, MonoidHom.pow_apply]
    cases i with
    | some i => rw [coordinate, hh]
    | none => rw [coordinate, ← map_pow x, ← map_pow y, square_halfSum, map_prod, map_prod]; simp_rw [hh]
  rw [← point_product (x ^ 2), ← point_product (y ^ 2)]
  simp_rw [he]

variable {G : Type*} [Group G] {ρ : G →* Mat m} {ι : Point (X m) →* G}

omit [NeZero m] in
theorem same_projection (t : VectorTorus ρ ι) {x y : Point (X m)} (h : ρ (ι x) = ρ (ι y)) :
    project x = project y := by
  rw [t.weights, t.weights] at h
  funext i
  apply Units.ext
  simpa [torus] using congrArg (fun Q : Mat m => Q (.inl i) (.inl i)) h

omit [NeZero m] in
theorem kernel_difference (t : VectorTorus ρ ι) {g h : G} (he : ρ g = ρ h) :
    ∃ u : Point (X m), g = h * ι u ∧ project u = 1 := by
  have hm := t.kernel (h⁻¹ * g) (by rw [map_mul, he, ← map_mul, inv_mul_cancel, map_one])
  obtain ⟨u,hu⟩ := hm
  refine ⟨u, by rw [hu, mul_inv_cancel_left], ?_⟩
  rw [← map_one project]
  apply same_projection t
  rw [hu, map_mul, he, ← map_mul, inv_mul_cancel, map_one ι]

theorem lift (t : VectorTorus ρ ι) (A : MulAut G) (f : Point (X m) → Point (X m))
    (hf : ∀ x, f (x ^ 2) = f x ^ 2) (h : ∀ x, ρ (A (ι x)) = ρ (ι (f x)))
    (x : Point (X m)) : A (ι x) = ι (f x) := by
  obtain ⟨y,rfl⟩ := square_root x
  obtain ⟨u,hu,hu'⟩ := kernel_difference t (h y)
  have hs : (f y * u) ^ 2 = f y ^ 2 := square_eq (by rw [map_mul, hu', mul_one])
  rw [hf, map_pow ι, map_pow A, hu, ← map_mul, ← map_pow, hs]

def flip (m : ℕ) : Equiv.Perm (Index m) := Equiv.swap (.inl none) (.inr none)

theorem diagram_axis (x : Point (X m)) (i : Half m) :
    project (x.comp (diagram m).toMonoidHom) i =
      if i = none then (project x i)⁻¹ else project x i := by
  change x (diagram m (Multiplicative.ofAdd (axis i))) = _
  rw [diagram_apply, map_div, map_zpow]
  have ha : axis i (twice none) = if i = none then 2 else 0 := twice_apply none i
  rw [ha]
  cases i <;> simp [project, sq, div_eq_mul_inv, mul_comm]

theorem diagram_weight (x : Point (X m)) (i : Index m) :
    torus (project (x.comp (diagram m).toMonoidHom)) i = torus (project x) (flip m i) := by
  cases i <;> simp only [torus, diagram_axis] <;> rename_i j <;> cases j <;>
    simp [flip, Equiv.swap_apply_def]

theorem quasi_weight (x : Point (X m)) (i : Index m) :
    torus (project (quasi x)) i = star (torus (project x) (realIndex m i)) := by
  have h (j : Index m) : torus (project (quasi x)) j =
      star (torus (project (x.comp (outer m).toMonoidHom)) j) := by
    cases j with
    | inl j => rfl
    | inr j =>
      let z := x (outer m (Multiplicative.ofAdd (axis j)))
      change (↑(star z : ℂˣ)⁻¹ : ℂ) = star (↑(z⁻¹ : ℂˣ) : ℂ)
      rw [← star_inv, Units.coe_star]
  rw [h, outer, realIndex]
  split
  · rw [diagram_weight]; rfl
  rfl

theorem diagram_action (t : VectorTorus ρ ι) {A : MulAut G}
    (ha : ∀ g i j, ρ (A g) i j = ρ g (flip m i) (flip m j))
    (x : Point (X m)) : A (ι x) = ι (x.comp (diagram m).toMonoidHom) := by
  apply lift t A (fun y => y.comp (diagram m).toMonoidHom) (fun _ => rfl) _ x
  intro y
  ext i j
  rw [ha, t.weights, t.weights, Matrix.diagonal_apply, Matrix.diagonal_apply, diagram_weight]
  simp

theorem quasi_action (t : VectorTorus ρ ι) {S : MulAut G}
    (hs : ∀ g i j, ρ (S g) i j = star (ρ g (realIndex m i) (realIndex m j)))
    (x : Point (X m)) : S (ι x) = ι (quasi x) := by
  apply lift t S quasi _ _ x
  · intro y
    apply MonoidHom.ext
    intro i
    simp [quasi]
  intro y
  ext i j
  rw [hs, t.weights, t.weights, Matrix.diagonal_apply, Matrix.diagonal_apply, quasi_weight]
  by_cases h : i = j <;> simp [h]

theorem adjust (hk : RealEllipticKernelStatement.{0}) (t : VectorTorus ρ ι) {A : MulAut G}
    (ha : ∀ g i j, ρ (A g) i j = ρ g (flip m i) (flip m j))
    (h : G) (hh : ρ (A h) = ρ h) : ∃ d : Point (X m), A (h * ι d) = h * ι d := by
  obtain ⟨u,hu,hu'⟩ := kernel_difference t hh
  obtain ⟨d,hd⟩ := (hk m ℂˣ u).mpr (fun i => congrFun hu' (some i))
  exact ⟨d, by rw [map_mul, hu, diagram_action t ha, mul_assoc, ← map_mul ι, hd]⟩

variable {L : Type*} [MulAction G L] {U V : Subgroup G} {matrix : L → Mat m}

/-- Right adjustment fixes the diagram action and preserves the entire torus embedding. -/
theorem diagonalizer (hk : RealEllipticKernelStatement.{0}) (t : VectorTorus ρ ι)
    (r : Realization ρ U V matrix) {A : MulAut G}
    (ha : ∀ g i j, ρ (A g) i j = ρ g (flip m i) (flip m j))
    {Y : L} {e : Index m → ℂ} (hy : matrix Y = Matrix.diagonal e)
    (h : G) (hh : ρ (A h) = ρ h) :
    ∃ g : G, A g = g ∧ g • Y = h • Y ∧ ∀ x, g * ι x * g⁻¹ = h * ι x * h⁻¹ := by
  obtain ⟨d,hd⟩ := adjust hk t ha h hh
  refine ⟨h * ι d,hd,?_,?_⟩
  · rw [mul_smul, r.diagonal_fixes hy (t.weights d)]
  intro x
  exact conjugate_mul h d x

end EllipticKernel

end Langlands.Endoscopy.Real
