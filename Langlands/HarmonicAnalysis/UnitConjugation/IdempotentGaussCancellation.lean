import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCompactAverageCancellation
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentLocalGaussFactorization

/-! # Uniform cancellation on compact subgroups in a Gauss neighborhood -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

open MeasureTheory Metric Set

universe u v

variable (F : Type u) [NontriviallyNormedField F] [ProperSpace F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
  [IsModuleTopology F A] [IsUltrametricDist A] [MeasurableSpace A] [BorelSpace A]
  {e : A}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e
local notation "Lower" => offDiagonalCorner F (1 - e)

/-- The Gauss factor bounds can be chosen uniformly for all compact subgroups
of one compact subset of a Gauss neighborhood. -/
def IdempotentGaussCancellationStatement
    (F : Type u) [NontriviallyNormedField F] [ProperSpace F] {A : Type v} [NormedRing A]
    [NormedAlgebra F A] [FiniteDimensional F A] [IsModuleTopology F A] [IsUltrametricDist A]
    [MeasurableSpace A] [BorelSpace A] (e : A) : Prop :=
  ∀ he : IsIdempotentElem e, ∃ U : Set Aˣ, IsOpen U ∧ (1 : Aˣ) ∈ U ∧
    ∀ K : Set Aˣ, IsCompact K → K ⊆ U →
    ∀ Y : Set (Subalgebra.centralizer F (Set.singleton e)), IsCompact Y →
    ∀ (f : SchwartzBruhat A) (κ : ℝ), 0 ≤ κ →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ Y, (y : A) ∈ regularSet F A →
      ∀ (H : Subgroup Aˣ) [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
        [SecondCountableTopology H], (H : Set Aˣ) ⊆ K →
      ∀ (ν : Measure H) [IsFiniteMeasure ν] [ν.IsMulRightInvariant]
        (μ : Measure (offDiagonalCorner F e)) [μ.IsAddHaarMeasure]
        (c : Aˣ) (a : (Subalgebra.centralizer F (Set.singleton e))ˣ),
      let j := Units.map (Subalgebra.centralizer F (Set.singleton e)).val.toMonoidHom
      ∀ (r δ : ℝ), 0 < r → 0 ≤ δ →
      (∀ t ∈ closedBall (0 : offDiagonalCorner F e) r, (upperCornerUnit F he t)⁻¹ ∈ H) →
      (∀ z : offDiagonalCorner F e, ‖upperCornerConj F a z‖ ≤ δ * ‖z‖) →
      (∀ z : offDiagonalCorner F (1 - e), ‖conjugationLinearEquiv F (j a) (z : A)‖ ≤ κ * ‖z‖) →
      C * δ * (‖(c : A)‖ * ‖((c⁻¹ : Aˣ) : A)‖) ≤ ‖adjointEta F (y : A)‖ * r →
      (∀ d : Aˣ, (∫ z : offDiagonalCorner F e,
        f (conjugationHomeomorph (d * (upperCornerUnit F he z)⁻¹) (y : A)) ∂μ) = 0) →
      (∫ k : H, f (conjugationHomeomorph (c * j a * (k : Aˣ)) (y : A)) ∂ν) = 0

theorem idempotentGaussCancellation : IdempotentGaussCancellationStatement F (A := A) e := by
  intro he
  obtain ⟨U, hU, hOne, l, m, n, hl, hm, _, hGauss⟩ := idempotentLocalGaussFactorization F he
  refine ⟨U, hU, hOne, ?_⟩
  intro K hK hKU Y hY f κ hκ
  let j := Units.map (Levi).val.toMonoidHom
  let Ki := (Subtype.val : U → Aˣ) ⁻¹' K
  have hKi : IsCompact Ki := _root_.Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
    (fun u hu => ⟨⟨u, hKU hu⟩, rfl⟩)
  obtain ⟨L₀, hL₀⟩ := hKi.exists_bound_of_continuousOn hl.continuousOn
  let L := max 1 L₀
  let Mnorm (k : U) := ‖(j (m k) : A)‖ * ‖(((j (m k))⁻¹ : Aˣ) : A)‖
  have hMnorm : Continuous Mnorm := by
    have hVal : Continuous (fun k : U => ((m k).val : A)) :=
      continuous_subtype_val.comp (Units.continuous_val.comp hm)
    have hInv : Continuous (fun k : U => (((m k)⁻¹ : Leviˣ).val : A)) :=
      continuous_subtype_val.comp (Units.continuous_coe_inv.comp hm)
    exact hVal.norm.mul hInv.norm
  obtain ⟨M₀, hM₀⟩ := hKi.exists_bound_of_continuousOn hMnorm.continuousOn
  let M := max 1 M₀
  have hM : 1 ≤ M := le_max_left _ _
  let R := 1 + ‖(1 : A)‖ + κ * L
  have hR : 1 ≤ R := by
    have : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
    dsimp [R]
    linarith [norm_nonneg (1 : A), mul_nonneg hκ this]
  obtain ⟨C₀, hC₀, hCancel⟩ := idempotentCompactAverageCancellation F he Y hY f
  refine ⟨C₀ * R ^ 2 * M, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hR)) hM, ?_⟩
  intro y hy hyReg H _ _ _ _ hHK ν _ _ μ _ c a ja r δ hr hδ hBall hUpper hLower hSmall hTotal
  let v (k : H) : U := ⟨k, hKU (hHK k.property)⟩
  let Lunit (k : H) := upperCornerUnit F he.one_sub (l (v k))
  let g (k : H) := ja a * Lunit k * (ja a)⁻¹
  let b (k : H) := c * g k
  let B := (‖(c : A)‖ * ‖((c⁻¹ : Aˣ) : A)‖) * R ^ 2
  have hB : 0 ≤ B := by positivity
  have hNorm (k : H) : ‖conjugationLinearEquiv F (ja a) (l (v k) : A)‖ ≤ κ * L :=
    (hLower (l (v k))).trans (mul_le_mul_of_nonneg_left
      ((hL₀ (v k) (hHK k.property)).trans (le_max_right _ _)) hκ)
  have hG (k : H) : ‖(g k : A)‖ ≤ R ∧ ‖(((g k)⁻¹ : Aˣ) : A)‖ ≤ R := by
    let z := conjugationLinearEquiv F (ja a) (l (v k) : A)
    have hVal : (g k : A) = 1 + z := by
      change (ja a : A) * (1 + (l (v k) : A)) * ((ja a)⁻¹ : Aˣ).val = 1 + z
      simp only [z, conjugationLinearEquiv_apply, mul_add, mul_one, add_mul, Units.mul_inv]
    have hInv : (((g k)⁻¹ : Aˣ) : A) = 1 - z := by
      simp only [g, mul_inv_rev, inv_inv]
      change (ja a : A) * ((1 - (l (v k) : A)) * ((ja a)⁻¹ : Aˣ).val) = 1 - z
      simp only [← mul_assoc, z, conjugationLinearEquiv_apply, mul_sub, mul_one, sub_mul,
        Units.mul_inv]
    have hz : ‖(1 : A)‖ + ‖z‖ ≤ R := by
      dsimp [R]
      linarith [hNorm k]
    rw [hVal, hInv]
    exact ⟨(norm_add_le _ _).trans hz, (norm_sub_le _ _).trans hz⟩
  have hBcap (k : H) : ‖(b k : A)‖ * ‖(((b k)⁻¹ : Aˣ) : A)‖ ≤ B := by
    obtain ⟨hg, hinv⟩ := hG k
    have h₁ : ‖(b k : A)‖ ≤ ‖(c : A)‖ * R :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
    have h₂ : ‖(((b k)⁻¹ : Aˣ) : A)‖ ≤ R * ‖((c⁻¹ : Aˣ) : A)‖ := by
      simp only [b, mul_inv_rev, Units.val_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
    calc
      _ ≤ (‖(c : A)‖ * R) * (R * ‖((c⁻¹ : Aˣ) : A)‖) :=
        mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
      _ = B := by dsimp only [B]; ring
  have hMcap (k : H) : Mnorm (v k) ≤ M :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM₀ (v k) (hHK k.property)).trans (le_max_right _ _))
  apply hCancel y hy hyReg H ν μ c a (l ∘ v) (m ∘ v) (n ∘ v) (fun k => hGauss (v k))
    r δ B M hr hδ hB (zero_le_one.trans hM) hBall hUpper
  · simpa only [b, g, Lunit, Function.comp_apply, mul_assoc] using hBcap
  · exact hMcap
  · calc
      _ = C₀ * R ^ 2 * M * δ * (‖(c : A)‖ * ‖((c⁻¹ : Aˣ) : A)‖) := by
        dsimp only [B]
        ring
      _ ≤ _ := hSmall
  · exact hTotal

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
