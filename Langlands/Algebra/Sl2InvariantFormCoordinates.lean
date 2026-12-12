import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Tactic

/-! # Null coordinates for an invariant form on an `sl₂` triple -/

set_option autoImplicit false

noncomputable section

namespace IsSl2Triple

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {h e f : L}
  (t : IsSl2Triple h e f)

/-- The null-coordinate vector `u E + v F + y H` in the subalgebra of the triple. -/
def nullCoordinateMap : (Fin 3 → ℝ) →ₗ[ℝ] t.toLieSubalgebra ℝ where
  toFun x := ⟨x 0 • e + x 1 • f + x 2 • h,
    (mem_toLieSubalgebra_iff (R := ℝ)).mpr ⟨x 0, x 1, x 2, by rw [t.lie_e_f]⟩⟩
  map_add' x y := by
    apply Subtype.ext
    change (x 0 + y 0) • e + (x 1 + y 1) • f + (x 2 + y 2) • h =
      (x 0 • e + x 1 • f + x 2 • h) + (y 0 • e + y 1 • f + y 2 • h)
    simp only [add_smul]
    abel
  map_smul' c x := by
    apply Subtype.ext
    change (c * x 0) • e + (c * x 1) • f + (c * x 2) • h =
      c • (x 0 • e + x 1 • f + x 2 • h)
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]

variable (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hs : B.IsSymm)

include hB hs in
/-- The pairing in the root-triple coordinates is a scalar times the split
quadratic polarization. -/
theorem apply_nullCoordinateMap (x y : Fin 3 → ℝ) :
    B (t.nullCoordinateMap x : L) (t.nullCoordinateMap y : L) =
      B e f * (x 0 * y 1 + x 1 * y 0 + 2 * x 2 * y 2) := by
  have he := t.lie_h_e_smul ℝ
  have hf := t.lie_lie_smul_f ℝ
  have hEe : B e e = 0 := by
    have h := hB h e e
    simp only [he, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    linarith
  have hFf : B f f = 0 := by
    have h := hB h f f
    simp only [hf, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      neg_neg] at h
    linarith
  have hHe : B h e = 0 := by
    have h := hB h h e
    rw [lie_self, map_zero, LinearMap.zero_apply, he, map_smul, smul_eq_mul] at h
    linarith
  have hHf : B h f = 0 := by
    have h := hB h h f
    rw [lie_self, map_zero, LinearMap.zero_apply, hf, map_neg, map_smul, smul_eq_mul, neg_neg] at h
    linarith
  have hh : B h h = 2 * B e f := by
    have hh := hB e f h
    rw [t.lie_e_f, ← lie_skew e h, he, map_neg, map_smul, smul_eq_mul, neg_neg, hs.eq f e] at hh
    exact hh
  change B (x 0 • e + x 1 • f + x 2 • h) (y 0 • e + y 1 • f + y 2 • h) = _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hEe, hFf, hHe, hHf, hh, hs.eq e h, hs.eq f h, hs.eq f e]
  ring

/-- A nonzero opposite-root pairing identifies the span of the triple with
its three real coordinates. -/
def nullCoordinateEquiv (hne : B e f ≠ 0) : (Fin 3 → ℝ) ≃ₗ[ℝ] t.toLieSubalgebra ℝ := by
  apply LinearEquiv.ofBijective t.nullCoordinateMap
  constructor
  · intro x y hxy
    have hpair (z : Fin 3 → ℝ) :
        x 0 * z 1 + x 1 * z 0 + 2 * x 2 * z 2 =
        y 0 * z 1 + y 1 * z 0 + 2 * y 2 * z 2 := by
      apply mul_left_cancel₀ hne
      rw [← t.apply_nullCoordinateMap B hB hs, ← t.apply_nullCoordinateMap B hB hs, hxy]
    funext j
    fin_cases j
    · simpa using hpair ![0, 1, 0]
    · simpa using hpair ![1, 0, 0]
    · have h := hpair ![0, 0, 1]
      simp at h
      exact h
  · intro x
    obtain ⟨u, v, y, hxy⟩ := (mem_toLieSubalgebra_iff (R := ℝ)).mp x.property
    refine ⟨![u, v, y], Subtype.ext ?_⟩
    change u • e + v • f + y • h = (x : L)
    rw [hxy, t.lie_e_f]

@[simp]
theorem nullCoordinateEquiv_apply (hne : B e f ≠ 0) (x : Fin 3 → ℝ) :
    t.nullCoordinateEquiv B hB hs hne x = t.nullCoordinateMap x := rfl

include hB hs in
/-- The invariant quadratic form on the split root subalgebra is
`2 B(E,F) (uv + y²)` in these coordinates. -/
theorem apply_nullCoordinateMap_self (x : Fin 3 → ℝ) :
    B (t.nullCoordinateMap x : L) (t.nullCoordinateMap x : L) =
      2 * B e f * (x 0 * x 1 + x 2 ^ 2) := by
  rw [t.apply_nullCoordinateMap B hB hs]
  ring

end IsSl2Triple
