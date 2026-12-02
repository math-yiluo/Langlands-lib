import Langlands.Analysis.Local.CompactFiberCancellation
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentFiberSupportBound

/-! # Cancellation of compact averages in contracting Gauss coordinates -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

open Function MeasureTheory Metric Set

universe u v

variable (F : Type u) [NontriviallyNormedField F] [ProperSpace F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
  [IsUltrametricDist A] {e : A}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e
local notation "Lower" => offDiagonalCorner F (1 - e)

omit [ProperSpace F] [FiniteDimensional F A] [IsUltrametricDist A] in
private theorem upperCornerUnit_mul_inv (he : IsIdempotentElem e) (n t : Upper) :
    upperCornerUnit F he n * (upperCornerUnit F he t)⁻¹ =
      (upperCornerUnit F he (-n + t))⁻¹ := by
  let j := upperCornerUnitsHom F he
  have h : (Multiplicative.ofAdd n : Multiplicative Upper) * (Multiplicative.ofAdd t)⁻¹ =
      (Multiplicative.ofAdd (-n + t))⁻¹ := by
    change n + -t = -(-n + t)
    abel
  change j (Multiplicative.ofAdd n) * (j (Multiplicative.ofAdd t))⁻¹ =
    (j (Multiplicative.ofAdd (-n + t)))⁻¹
  simpa only [map_mul, map_inv] using congrArg j h

variable [MeasurableSpace A] [BorelSpace A]

/-- A contracting Levi unit forces cancellation once the complete upper-fiber
support fits inside the ball of right translations of a compact group. -/
def IdempotentCompactAverageCancellationStatement (F : Type u) [NontriviallyNormedField F]
    [ProperSpace F] {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
    [IsUltrametricDist A] (e : A) [MeasurableSpace A] [BorelSpace A] : Prop :=
  ∀ (he : IsIdempotentElem e) (Y : Set (Subalgebra.centralizer F (Set.singleton e))),
    IsCompact Y → ∀ (f : SchwartzBruhat A),
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ y ∈ Y, (y : A) ∈ regularSet F A →
      ∀ (H : Subgroup Aˣ) [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
        [SecondCountableTopology H] (ν : Measure H) [IsFiniteMeasure ν] [ν.IsMulRightInvariant]
        (μ : Measure (offDiagonalCorner F e)) [μ.IsAddHaarMeasure],
      ∀ (c : Aˣ) (a : (Subalgebra.centralizer F (Set.singleton e))ˣ)
        (l : H → offDiagonalCorner F (1 - e))
        (m : H → (Subalgebra.centralizer F (Set.singleton e))ˣ)
        (n : H → offDiagonalCorner F e),
      let j := Units.map (Subalgebra.centralizer F (Set.singleton e)).val.toMonoidHom
      let b (k : H) := c * j a * upperCornerUnit F he.one_sub (l k) * (j a)⁻¹
      (∀ k : H, (k : Aˣ) = upperCornerUnit F he.one_sub (l k) * j (m k) *
        upperCornerUnit F he (n k)) →
      ∀ (r δ B M : ℝ), 0 < r → 0 ≤ δ → 0 ≤ B → 0 ≤ M →
      (∀ t ∈ Metric.closedBall (0 : offDiagonalCorner F e) r, (upperCornerUnit F he t)⁻¹ ∈ H) →
      (∀ z : offDiagonalCorner F e, ‖upperCornerConj F a z‖ ≤ δ * ‖z‖) →
      (∀ k : H, ‖(b k : A)‖ * ‖(((b k)⁻¹ : Aˣ) : A)‖ ≤ B) →
      (∀ k : H, ‖(j (m k) : A)‖ * ‖(((j (m k))⁻¹ : Aˣ) : A)‖ ≤ M) →
      C * δ * B * M ≤ ‖adjointEta F (y : A)‖ * r →
      (∀ d : Aˣ, (∫ z : offDiagonalCorner F e,
        f (conjugationHomeomorph (d * (upperCornerUnit F he z)⁻¹) (y : A)) ∂μ) = 0) →
      (∫ k : H, f (conjugationHomeomorph (c * j a * (k : Aˣ)) (y : A)) ∂ν) = 0

theorem idempotentCompactAverageCancellation :
    IdempotentCompactAverageCancellationStatement F (A := A) e := by
  intro he Y hY f
  obtain ⟨C, hC, hSupport⟩ := idempotentFiberSupportBound (F := F) (A := A) (e := e)
    he Y hY (tsupport (f : A → ℂ)) f.hasCompactSupport
  refine ⟨C, hC, ?_⟩
  intro y hy hyReg H _ _ _ _ ν _ _ μ _ c a l m n j b hGauss r δ B M hr hδ hB hM
    hBall hContract hBoundB hBoundM hSmall hTotal
  have : ProperSpace Upper := FiniteDimensional.proper F Upper
  let U := upperCornerUnit F he
  let g (k : H) := f (conjugationHomeomorph (c * j a * (k : Aˣ)) (y : A))
  let K (q : H × Upper) :=
    f (conjugationHomeomorph (c * j a * (q.1 : Aˣ) * (U q.2)⁻¹) (y : A))
  let G (k : H) (z : Upper) :=
    f (conjugationHomeomorph (b k * j a * j (m k) * (U z)⁻¹) (y : A))
  have hU : Continuous (fun z : Upper => (U z)⁻¹) := Units.continuous_iff.mpr
    ⟨continuous_const.sub continuous_subtype_val, continuous_const.add continuous_subtype_val⟩
  have hK : Continuous K := by
    have hG : Continuous (fun q : H × Upper => c * j a * (q.1 : Aˣ) * (U q.2)⁻¹) :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
        (hU.comp continuous_snd)
    exact f.continuous.comp
      (((Units.continuous_val.comp hG).mul continuous_const).mul
        (Units.continuous_coe_inv.comp hG))
  have hEq (k : H) (t : Upper) : K (k, t) = G k (-n k + t) := by
    have hFact : c * j a * (k : Aˣ) * (U t)⁻¹ =
        b k * j a * j (m k) * (U (n k) * (U t)⁻¹) := by
      have hBk : b k * j a = c * j a * upperCornerUnit F he.one_sub (l k) := by
        change c * j a * upperCornerUnit F he.one_sub (l k) * (j a)⁻¹ * j a = _
        simp only [mul_assoc, inv_mul_cancel, mul_one]
      rw [hBk, hGauss k]
      simp only [mul_assoc, U]
    dsimp only [K, G]
    rw [hFact, show U (n k) * (U t)⁻¹ = (U (-n k + t))⁻¹ from upperCornerUnit_mul_inv F he _ _]
  have hSupports (k : H) : support (G k) ⊆ closedBall (0 : Upper) r := by
    intro z hz
    have hs : conjugationLinearEquiv F (b k)
        (conjugationLinearEquiv F (j a)
          (conjugationLinearEquiv F (j (m k)) ((y : A) + (upperCornerAdjoint F y z : A)))) ∈
        tsupport (f : A → ℂ) := by
      apply subset_tsupport
      change G k z ≠ 0 at hz
      simp only [G, conjugationHomeomorph_mul, conjugationHomeomorph_apply (U z)⁻¹,
        inv_inv, U, upperCornerUnit_inv_conj, ← upperCornerAdjoint_apply] at hz
      exact hz
    have h := hSupport y hy hyReg a (m k) (b k) δ hδ hContract z hs
    have hB' : 0 ≤ C * δ := mul_nonneg (zero_le_one.trans hC) hδ
    have hMul : ‖adjointEta F (y : A)‖ * ‖z‖ ≤ ‖adjointEta F (y : A)‖ * r :=
      h.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left (hBoundB k) hB')
        (hBoundM k) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hB' hB)).trans
        hSmall
    have hη : 0 < ‖adjointEta F (y : A)‖ := norm_pos_iff.mpr hyReg
    exact mem_closedBall_zero_iff.mpr (le_of_mul_le_mul_left hMul hη)
  change (∫ k, g k ∂ν) = 0
  apply Langlands.Analysis.compactFiberCancellation ν μ r hr g K hK
  · intro t ht
    refine ⟨⟨(U t)⁻¹, hBall t ht⟩, fun k => ?_⟩
    simp only [K, g, Subgroup.coe_mul, mul_assoc]
  · intro k
    simp_rw [hEq]
    exact Langlands.Analysis.setIntegral_translate_eq_zero_of_support_ball
      μ (G k) r (-n k) (hSupports k) (hTotal _)

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
