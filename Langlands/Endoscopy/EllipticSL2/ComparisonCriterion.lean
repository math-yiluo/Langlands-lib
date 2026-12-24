import Langlands.Endoscopy.EllipticSL2.AuxiliaryTopology
import Langlands.Endoscopy.EllipticSL2.TorusExtension
import Langlands.Endoscopy.EllipticSL2.Transfer

/-! # Detecting the squared χ-parameter from factors and orbital transfer -/

noncomputable section

open scoped MatrixGroups

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [NontriviallyNormedField F] {d : F} [Fact (¬ IsSquare d)] [CharZero F]
  (χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ)

/-- Ratio of the proposed torus character to the inverse restriction of χ. -/
def comparisonQuotient : Torus d →* ℂˣ := θ / inverseRestriction χ

omit [Fact (¬ IsSquare d)] [CharZero F] in
theorem comparisonQuotient_mul (z : Torus d) :
    comparisonQuotient χ θ z * inverseRestriction χ z = θ z :=
  div_mul_cancel _ _

omit [CharZero F] in
theorem comparisonQuotient_hilbertMap (hχ : IsChi d χ) (x : (Extension d)ˣ) :
    comparisonQuotient χ θ (hilbertMap d x) = rootParameter χ x * θ (hilbertMap d x) := by
  rw [hχ.parameter]
  change θ _ / (χ _)⁻¹ = _
  rw [div_inv_eq_mul, mul_comm]
  rfl

/-- Every singular torus point is a quotient of two regular points. -/
theorem torusCharacter_eq_one_of_regular {η : Torus d →* ℂˣ}
    (h : ∀ z : Torus d, z.val.val.im ≠ 0 → η z = 1) (z : Torus d) : η z = 1 := by
  by_cases hz : z.val.val.im ≠ 0
  · exact h z hz
  push Not at hz
  have ha : z.val.val.re ≠ 0 := fun e => z.val.ne_zero (QuadraticAlgebra.ext e hz)
  have hw : (cayley d 1).val.val.im ≠ 0 := by
    rw [cayley_im, mul_one]
    exact div_ne_zero two_ne_zero (cayley_den_ne_zero d 1)
  have hwz : (z * cayley d 1).val.val.im ≠ 0 := by
    change (z.val.val * (cayley d 1).val.val).im ≠ 0
    rw [QuadraticAlgebra.im_mul, hz]
    simpa using mul_ne_zero ha hw
  simpa only [map_mul, h _ hw, mul_one] using h _ hwz

theorem comparison_iff_regular (hχ : IsChi d χ) :
    (∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) ↔
      ∀ z : Torus d, z.val.val.im ≠ 0 → comparisonQuotient χ θ z = 1 := by
  constructor
  · intro ht z _
    obtain ⟨x,rfl⟩ := hilbertMap_surjective z
    rw [comparisonQuotient_hilbertMap χ θ hχ, ht]
  · intro h x
    rw [← comparisonQuotient_hilbertMap χ θ hχ]
    exact torusCharacter_eq_one_of_regular h _

variable (s t : Fˣ)

theorem pinnedClassical_quotient (z : Torus d) (δ : SL(2, F)) :
    pinnedClassical χ θ s t z δ = pinnedClassical χ (inverseRestriction χ) s t z δ *
      (comparisonQuotient χ θ z : ℂ) := by
  by_cases hm : Matches z δ
  · rw [pinnedClassical, pinnedClassical, dite_eq_left hm, dite_eq_left hm,
      ← comparisonQuotient_mul χ θ z, Units.val_mul]
    ring
  · simp [pinnedClassical, hm]

variable (ρ : (Extension d)ˣ →* ℂˣ) (hl : LocalClasses d)

private theorem cancel_quotient {a : ℂ} {b : ℂˣ} (ha : a ≠ 0) (h : a * (b : ℂ) = a) : b = 1 :=
  Units.ext (mul_left_cancel₀ ha (h.trans (mul_one a).symm))

omit [CharZero F] in
private theorem weight_ne_zero {x : F} (hx : x ≠ 0) : normWeight d x ≠ 0 := by
  intro h
  have he := normWeight_sq (d := d) hx
  simp [h] at he

/-- Testing the pinned comparison on matching regular elements forces the parameter. -/
theorem pinnedAuxiliary_comparison_iff (hχ : IsChi d χ) :
    (∀ (p : auxiliaryPullback d) (δ : SL(2, F)), Matches (rootProjection d p.val.2) δ →
      (pinnedAuxiliary ρ χ θ s t δ).val p.val.1 =
        pinnedRoot t p.val.2 δ * (auxiliaryMu ρ hl p : ℂ)) ↔
    ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1 := by
  refine ⟨fun h => (comparison_iff_regular χ θ hχ).mpr ?_,
    fun ht p δ _ => pinnedAuxiliary_comparison ρ hl hχ ht s t p δ⟩
  intro z hz
  obtain ⟨y,hy⟩ := hilbertMap_surjective z
  let p : auxiliaryPullback d := ⟨(y,rootSection d z), hy.trans (rootProjection_section z).symm⟩
  have hm : Matches z (embed d z) := ⟨hz,rfl⟩
  have hm' : Matches (rootProjection d p.val.2) (embed d z) := by
    change Matches (rootProjection d (rootSection d z)) _
    rwa [rootProjection_section]
  have hc := (hχ.comparison_iff (inverseRestriction χ)).mpr rfl
  have he := (h p _ hm').trans (pinnedAuxiliary_comparison ρ hl hχ hc s t p (embed d z)).symm
  change pinnedClassical χ θ s t (hilbertMap d y) (embed d z) * (ρ y : ℂ) =
    pinnedClassical χ (inverseRestriction χ) s t (hilbertMap d y) (embed d z) * (ρ y : ℂ) at he
  rw [hy, pinnedClassical_quotient χ θ] at he
  apply cancel_quotient _ (mul_right_cancel₀ (ρ y).ne_zero he)
  rw [pinnedClassical_eq χ _ hl hχ hc s t hm, classSign_eq]
  change _ * normWeight d (z.val.val.im / z.val.val.im) ≠ 0
  rw [div_self hz, normWeight_one, mul_one]
  exact mul_ne_zero (mul_ne_zero (weight_ne_zero (neg_ne_zero.mpr one_ne_zero))
    (weight_ne_zero t.ne_zero)) (weight_ne_zero hz)

variable {u : Fˣ} (f : SL(2, F) → ℂ) (v : AbsoluteValue F ℝ) (L : ℂ)

theorem auxiliaryOrbitSum_quotient {z : Torus d} (ν : OrbitMeasures z u) (y : (Extension d)ˣ) :
    auxiliaryOrbitSum ν f v L t ρ χ θ s y =
      auxiliaryOrbitSum ν f v L t ρ χ (inverseRestriction χ) s y *
        (comparisonQuotient χ θ (hilbertMap d y) : ℂ) := by
  unfold auxiliaryOrbitSum
  apply orbitSum_scale
  intro δ
  rw [auxiliaryLift_apply, auxiliaryLift_apply, whittakerClassical, whittakerClassical,
    pinnedClassical_quotient χ θ]
  ring

variable (m : RegularMeasures d u)

include hl in
/-- One transfer with no zeros on the regular locus detects the parameter. -/
theorem transfersAuxiliary_comparison_iff (hχ : IsChi d χ) (hL : L ^ 2 = normWeight d (-1))
    {g : Torus d → ℂ} (hg : Transfers f v L t m g)
    (hn : ∀ z : Torus d, z.val.val.im ≠ 0 → g z ≠ 0) :
    TransfersAuxiliary f v L t ρ χ θ s m (auxiliaryLift ρ g) ↔
    ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1 := by
  have hc (θ' : Torus d →* ℂˣ) (ht : ∀ x, rootParameter χ x * θ' (hilbertMap d x) = 1) :
      TransfersAuxiliary f v L t ρ χ θ' s m (auxiliaryLift ρ g) := by
    rw [← auxiliaryComparison_lift hl, transfersAuxiliary_iff f v L t ρ χ θ' s hl m hχ ht,
      transfersRoot_iff f v L t hl m hL]
    exact hg
  refine ⟨fun h => (comparison_iff_regular χ θ hχ).mpr ?_,hc θ⟩
  intro z hz
  obtain ⟨y,hy⟩ := hilbertMap_surjective z
  have he := h z hz y hy
  have hi := hc _ ((hχ.comparison_iff _).mpr rfl) z hz y hy
  rw [auxiliaryOrbitSum_quotient χ θ, ← hi, hy] at he
  refine cancel_quotient ?_ he.symm
  rw [auxiliaryLift_apply, hy]
  exact mul_ne_zero (hn z hz) (ρ y).ne_zero

end Langlands.Endoscopy.EllipticSL2
