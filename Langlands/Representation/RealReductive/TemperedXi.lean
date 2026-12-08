import Langlands.Representation.RealReductive.SphericalFunction
import Langlands.Representation.RealReductive.Tempered

/-!
# Tempered representations by domination of coefficients by `Ξ` on `⁰G`

For a linear real reductive group `R : RealReductiveGroup 𝔸 G`, a Hilbert representation
`π : HilbertRepresentation G` and Iwasawa coordinates `d : R.IwasawaCoordinates`, this module
defines

* `IsTemperedXi R π d`: `π` is unitary on `⁰G = R.zeroGroup` (`IsUnitaryOnZeroGroup`), and
  for all `v, w` in the `K`-finite vectors `Langlands.Archimedean.kFiniteVectors` of `π`,
  `K = R.maximalCompact`, there is a real `C` with
  `‖⟪v, π(g) w⟫‖ ≤ C * Ξ(g)` for every `g ∈ ⁰G`, where
  `Ξ = RealReductiveGroup.sphericalXi d` is Harish-Chandra's spherical function.

This is Knapp's definition of a tempered representation (Knapp 1986, §VII.11, printed p. 198)
and condition (d) of his Theorem 8.53 (printed p. 260), on `⁰G` and with the unitarity on `⁰G`
of `IsTempered`. The function `Ξ` is that of Wallach 1988, 3.6.1 (3) and 4.5.3.

The API lemmas unfold the definition, show that a constant in such a bound is nonnegative,
and show that the bound is preserved by sums and scalar multiples in each variable, hence
passes from spanning sets to their spans (`exists_norm_coefficient_le_of_mem_span`,
`isTemperedXi_of_span`). The comparison with `IsTempered` for a Haar measure of `⁰G`
(Knapp's condition (a)) is not part of this module.
-/

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v, w} G) (d : R.IwasawaCoordinates)

/-- **Tempered**, in the `Ξ` form (Knapp 1986, §VII.11, printed p. 198, and Theorem 8.53 (d),
printed p. 260, with `⁰G` in place of `G`): `π` is unitary on `⁰G`, and for all `K`-finite
vectors `v` and `w`, `K = R.maximalCompact`, the coefficient `g ↦ ⟪v, π(g) w⟫` is bounded in
absolute value on `⁰G = R.zeroGroup` by a multiple of Harish-Chandra's spherical function
`Ξ = RealReductiveGroup.sphericalXi d`, computed in the Iwasawa coordinates `d`. -/
def IsTemperedXi : Prop :=
  IsUnitaryOnZeroGroup R π ∧
    ∀ v ∈ Langlands.Archimedean.kFiniteVectors
        (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact,
      ∀ w ∈ Langlands.Archimedean.kFiniteVectors
          (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact,
        ∃ C : ℝ, ∀ g : R.zeroGroup,
          ‖⟪v, π.action (g : G) w⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi d (g : G)

/-- Unfolding `IsTemperedXi`. -/
theorem isTemperedXi_iff :
    IsTemperedXi R π d ↔
      IsUnitaryOnZeroGroup R π ∧
        ∀ v ∈ Langlands.Archimedean.kFiniteVectors
            (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact,
          ∀ w ∈ Langlands.Archimedean.kFiniteVectors
              (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact,
            ∃ C : ℝ, ∀ g : R.zeroGroup,
              ‖⟪v, π.action (g : G) w⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi d (g : G) :=
  Iff.rfl

variable {R π d}

/-! ## The bound for a pair of vectors -/

/-- A constant `C` with `‖⟪v, π(g) w⟫‖ ≤ C * Ξ(g)` on `⁰G` is nonnegative: at `g = 1`, the
left side is nonnegative and `Ξ(1) > 0` (`sphericalXi_pos`). -/
theorem nonneg_of_norm_coefficient_le {v w : π.Space} {C : ℝ}
    (h : ∀ g : R.zeroGroup,
      ‖⟪v, π.action (g : G) w⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi d (g : G)) :
    0 ≤ C := by
  have h1 := (norm_nonneg _).trans (h 1)
  exact nonneg_of_mul_nonneg_left h1 (RealReductiveGroup.sphericalXi_pos d _)

/-- The coefficient of `v` and `0` is bounded by `0 * Ξ`. -/
theorem norm_coefficient_zero_right_le (v : π.Space) (g : R.zeroGroup) :
    ‖⟪v, π.action (g : G) 0⟫_ℂ‖ ≤ 0 * RealReductiveGroup.sphericalXi d (g : G) := by
  rw [map_zero, inner_zero_right, norm_zero, zero_mul]

/-- The coefficient of `0` and `w` is bounded by `0 * Ξ`. -/
theorem norm_coefficient_zero_left_le (w : π.Space) (g : R.zeroGroup) :
    ‖⟪(0 : π.Space), π.action (g : G) w⟫_ℂ‖ ≤ 0 * RealReductiveGroup.sphericalXi d (g : G) := by
  rw [inner_zero_left, norm_zero, zero_mul]

/-- Bounds for `(v₁, w)` and `(v₂, w)` with constants `C₁` and `C₂` give a bound for
`(v₁ + v₂, w)` with constant `C₁ + C₂`. -/
theorem norm_coefficient_add_left_le {v₁ v₂ w : π.Space} {C₁ C₂ : ℝ}
    (h₁ : ∀ g : R.zeroGroup,
      ‖⟪v₁, π.action (g : G) w⟫_ℂ‖ ≤ C₁ * RealReductiveGroup.sphericalXi d (g : G))
    (h₂ : ∀ g : R.zeroGroup,
      ‖⟪v₂, π.action (g : G) w⟫_ℂ‖ ≤ C₂ * RealReductiveGroup.sphericalXi d (g : G))
    (g : R.zeroGroup) :
    ‖⟪v₁ + v₂, π.action (g : G) w⟫_ℂ‖ ≤ (C₁ + C₂) * RealReductiveGroup.sphericalXi d (g : G) := by
  rw [inner_add_left, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁ g) (h₂ g))

/-- Bounds for `(v, w₁)` and `(v, w₂)` with constants `C₁` and `C₂` give a bound for
`(v, w₁ + w₂)` with constant `C₁ + C₂`. -/
theorem norm_coefficient_add_right_le {v w₁ w₂ : π.Space} {C₁ C₂ : ℝ}
    (h₁ : ∀ g : R.zeroGroup,
      ‖⟪v, π.action (g : G) w₁⟫_ℂ‖ ≤ C₁ * RealReductiveGroup.sphericalXi d (g : G))
    (h₂ : ∀ g : R.zeroGroup,
      ‖⟪v, π.action (g : G) w₂⟫_ℂ‖ ≤ C₂ * RealReductiveGroup.sphericalXi d (g : G))
    (g : R.zeroGroup) :
    ‖⟪v, π.action (g : G) (w₁ + w₂)⟫_ℂ‖ ≤ (C₁ + C₂) * RealReductiveGroup.sphericalXi d (g : G) := by
  rw [map_add, inner_add_right, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁ g) (h₂ g))

/-- A bound for `(v, w)` with constant `C` gives a bound for `(c • v, w)` with constant
`‖c‖ * C`. -/
theorem norm_coefficient_smul_left_le {v w : π.Space} {C : ℝ}
    (h : ∀ g : R.zeroGroup,
      ‖⟪v, π.action (g : G) w⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi d (g : G))
    (c : ℂ) (g : R.zeroGroup) :
    ‖⟪c • v, π.action (g : G) w⟫_ℂ‖ ≤ (‖c‖ * C) * RealReductiveGroup.sphericalXi d (g : G) := by
  rw [inner_smul_left, norm_mul, Complex.norm_conj, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h g) (norm_nonneg c)

/-- A bound for `(v, w)` with constant `C` gives a bound for `(v, c • w)` with constant
`‖c‖ * C`. -/
theorem norm_coefficient_smul_right_le {v w : π.Space} {C : ℝ}
    (h : ∀ g : R.zeroGroup,
      ‖⟪v, π.action (g : G) w⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi d (g : G))
    (c : ℂ) (g : R.zeroGroup) :
    ‖⟪v, π.action (g : G) (c • w)⟫_ℂ‖ ≤ (‖c‖ * C) * RealReductiveGroup.sphericalXi d (g : G) := by
  rw [map_smul, inner_smul_right, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h g) (norm_nonneg c)

/-- **From spanning sets to their spans.** If every pair `v ∈ s`, `w ∈ t` has a coefficient
bounded on `⁰G` by a multiple of `Ξ`, then so does every pair `v ∈ span s`, `w ∈ span t`. -/
theorem exists_norm_coefficient_le_of_mem_span {s t : Set π.Space}
    (h : ∀ v ∈ s, ∀ w ∈ t, ∃ C : ℝ, ∀ g : R.zeroGroup,
      ‖⟪v, π.action (g : G) w⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi d (g : G))
    {v w : π.Space} (hv : v ∈ Submodule.span ℂ s) (hw : w ∈ Submodule.span ℂ t) :
    ∃ C : ℝ, ∀ g : R.zeroGroup,
      ‖⟪v, π.action (g : G) w⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi d (g : G) := by
  -- First the second variable, for `v ∈ s`.
  have hs : ∀ v ∈ s, ∀ w ∈ Submodule.span ℂ t, ∃ C : ℝ, ∀ g : R.zeroGroup,
      ‖⟪v, π.action (g : G) w⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi d (g : G) := by
    intro v hv w hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact h v hv w hw
    | zero => exact ⟨0, norm_coefficient_zero_right_le v⟩
    | add w₁ w₂ _ _ h₁ h₂ =>
      obtain ⟨C₁, hC₁⟩ := h₁
      obtain ⟨C₂, hC₂⟩ := h₂
      exact ⟨C₁ + C₂, norm_coefficient_add_right_le hC₁ hC₂⟩
    | smul c w _ hw =>
      obtain ⟨C, hC⟩ := hw
      exact ⟨‖c‖ * C, norm_coefficient_smul_right_le hC c⟩
  -- Then the first variable.
  induction hv using Submodule.span_induction with
  | mem v hv => exact hs v hv w hw
  | zero => exact ⟨0, norm_coefficient_zero_left_le w⟩
  | add v₁ v₂ _ _ h₁ h₂ =>
    obtain ⟨C₁, hC₁⟩ := h₁
    obtain ⟨C₂, hC₂⟩ := h₂
    exact ⟨C₁ + C₂, norm_coefficient_add_left_le hC₁ hC₂⟩
  | smul c v _ hv =>
    obtain ⟨C, hC⟩ := hv
    exact ⟨‖c‖ * C, norm_coefficient_smul_left_le hC c⟩

/-! ## Tempered representations in the `Ξ` form -/

namespace IsTemperedXi

/-- A representation tempered in the `Ξ` form is unitary on `⁰G`. -/
theorem isUnitaryOnZeroGroup (h : IsTemperedXi R π d) : IsUnitaryOnZeroGroup R π :=
  h.1

/-- The coefficient of two `K`-finite vectors is bounded on `⁰G` by a multiple of `Ξ`. -/
theorem exists_norm_coefficient_le (h : IsTemperedXi R π d) {v w : π.Space}
    (hv : v ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact)
    (hw : w ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact) :
    ∃ C : ℝ, ∀ g : R.zeroGroup,
      ‖⟪v, π.action (g : G) w⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi d (g : G) :=
  h.2 v hv w hw

/-- The constant in the bound of two `K`-finite vectors may be taken nonnegative. -/
theorem exists_nonneg_norm_coefficient_le (h : IsTemperedXi R π d) {v w : π.Space}
    (hv : v ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact)
    (hw : w ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : R.zeroGroup,
      ‖⟪v, π.action (g : G) w⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi d (g : G) := by
  obtain ⟨C, hC⟩ := h.exists_norm_coefficient_le hv hw
  exact ⟨C, nonneg_of_norm_coefficient_le hC, hC⟩

end IsTemperedXi

/-- **Temperedness from spanning sets.** If `π` is unitary on `⁰G` and the `K`-finite vectors
lie in the spans of sets `s` and `t` such that every pair `v ∈ s`, `w ∈ t` has a coefficient
bounded on `⁰G` by a multiple of `Ξ`, then `π` is tempered in the `Ξ` form. -/
theorem isTemperedXi_of_span (hU : IsUnitaryOnZeroGroup R π) {s t : Set π.Space}
    (hs : Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact ≤
        Submodule.span ℂ s)
    (ht : Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact ≤
        Submodule.span ℂ t)
    (h : ∀ v ∈ s, ∀ w ∈ t, ∃ C : ℝ, ∀ g : R.zeroGroup,
      ‖⟪v, π.action (g : G) w⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi d (g : G)) :
    IsTemperedXi R π d :=
  ⟨hU, fun _ hv _ hw => exists_norm_coefficient_le_of_mem_span h (hs hv) (ht hw)⟩

end Langlands.RealReductive
