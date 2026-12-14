import Langlands.Shimura.PEL.HarrisKottwitzVirtualCenterNorm
import Langlands.Shimura.PEL.HarrisKottwitzVirtualNormReciprocity

/-! # Local comparison of two virtual changes -/

noncomputable section

open NumberField Langlands.Global Langlands.CentralSimple Langlands.GroupScheme.SU3Root
open scoped TensorProduct NumberField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {γ : D.rationalInvolution.similitudes} (hD : D.IsDivision)
  (L : Type) [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
  [Algebra L K] (R : Type) [Field R] [Algebra ℚ R]

namespace VirtualChange

local notation "T" => D.similitudeSubfieldFixed γ hD

/-- The rational unit measuring a change of polarization. -/
def normUnit (b : VirtualChange (D := D) γ) : ℚˣ :=
  Units.map (Algebra.norm ℚ (S := T)) (fixedUnit hD b)

/-- The quotient of two changes, in fixed-field coordinates. -/
def ratio (b b₀ : VirtualChange (D := D) γ) : VirtualChange (D := D) γ :=
  ofFixedUnit hD (fixedUnit hD b * (fixedUnit hD b₀)⁻¹)

omit [IsScalarTower ℚ K A] in
private theorem fixed_ratio (b b₀ : VirtualChange (D := D) γ) :
    fixedUnit hD (ratio hD b b₀) = fixedUnit hD b * (fixedUnit hD b₀)⁻¹ :=
  Units.ext (Subtype.ext rfl)

omit [IsScalarTower ℚ K A] in
theorem ratio_mul (b b₀ : VirtualChange (D := D) γ) :
    (ratio hD b b₀).value * b₀.value = b.value := by
  have h : fixedUnit hD (ratio hD b b₀) * fixedUnit hD b₀ = fixedUnit hD b := by
    rw [fixed_ratio, inv_mul_cancel_right]
  exact congrArg (fun u : (T)ˣ => u.val.val.val) h

omit [IsScalarTower ℚ K A] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] [Algebra L K] in
theorem evenAt_normUnit (b : VirtualChange (D := D) γ) :
    b.EvenAt L R 1 ↔ IsRationalTensorNorm L R (normUnit hD b).val := by
  rw [evenAt_iff_norm hD, adjusted, map_one, one_mul]
  rfl

omit [IsScalarTower ℚ K A] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] [Algebra L K] in
theorem evenAt_iff_of_ratio (b b₀ : VirtualChange (D := D) γ)
    (h : (ratio hD b b₀).EvenAt L R 1) : b.EvenAt L R 1 ↔ b₀.EvenAt L R 1 := by
  have he : normUnit hD b = normUnit hD (ratio hD b b₀) * normUnit hD b₀ := by
    unfold normUnit
    rw [← map_mul, fixed_ratio]
    rw [inv_mul_cancel_right]
  rw [evenAt_normUnit hD, he, Units.val_mul, evenAt_normUnit hD]
  obtain ⟨x, hx⟩ := (evenAt_normUnit hD L R _).mp h
  unfold IsRationalTensorNorm
  rw [map_mul, ← hx]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨x⁻¹ * y, ?_⟩
    rw [Units.val_mul, map_mul, hy, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · rintro ⟨y, hy⟩
    exact ⟨x * y, by rw [Units.val_mul, map_mul, hy]⟩

end VirtualChange

open VirtualChange CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

/-- Local involution norms identify the away tests. Only the comparison of the
remaining two signs is then needed. -/
theorem VirtualDifferences.finiteParity_of_gram {p : ℕ} [Fact p.Prime]
    (hreg : IsRegularRational D γ) (β : VirtualDifferences (D := D) γ p)
    (b : VirtualChange (D := D) γ)
    (ha : ∀ w : PrimeToFinitePlace p, ∃ g : (FiniteCompletion ℚ w.val ⊗[ℚ] A)ˣ,
      (1 : FiniteCompletion ℚ w.val) ⊗ₜ[ℚ] (ratio hD (β.away w) b).value =
        D.rationalInvolution.baseChange _ g.val * g.val)
    (hp : β.atP.EvenAt L ℚ_[p] 1 ↔ (b.EvenAt L ℚ_[p] 1 ↔ b.EvenAt L ℝ 1)) :
    β.FiniteParity L := by
  refine β.finiteParity_of_normComparison L hD (normUnit hD b) ?_ ?_
  · intro w
    obtain ⟨g, hg⟩ := ha w
    exact (evenAt_iff_of_ratio hD L _ _ b (evenAt_of_gram L _ hD hreg _ g hg)).trans
      (evenAt_normUnit hD L _ b)
  · rwa [← evenAt_normUnit hD, ← evenAt_normUnit hD]

end Langlands.Shimura.PEL.KottwitzPointCount
