import Langlands.HarmonicAnalysis.UnitConjugation.CartanExponentCutoff
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentGaussCancellation

/-! # Compact average cancellation across all noncentral Cartan cuts -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open IdempotentCentralizer MeasureTheory Metric Set

universe u v w

variable (F : Type u) [NontriviallyNormedField F] [ProperSpace F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
  [IsModuleTopology F A] [IsUltrametricDist A] [MeasurableSpace A] [BorelSpace A]
  {I : Type w} [Fintype I] {p : I → A} (hp : CompleteOrthogonalIdempotents p)

/-- Nonvanishing of a cuspidal compact average forces bounded Cartan
exponents modulo the center once the exponent gap threshold is large enough. -/
def CartanGapCancellationStatement
    (F : Type u) [NontriviallyNormedField F] [ProperSpace F] {A : Type v} [NormedRing A]
    [NormedAlgebra F A] [FiniteDimensional F A] [IsModuleTopology F A] [IsUltrametricDist A]
    [MeasurableSpace A] [BorelSpace A] {I : Type w} [Fintype I] {p : I → A}
    (hp : CompleteOrthogonalIdempotents p) : Prop :=
  ∀ (Y : Set A), IsCompact Y → ∀ (f : SchwartzBruhat A),
  ∃ U : Set Aˣ, IsOpen U ∧ (1 : Aˣ) ∈ U ∧
    ∀ K : Set Aˣ, IsCompact K → K ⊆ U →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ y ∈ Y, y ∈ regularSet F A → (∀ i, Commute (p i) y) →
      (∀ (e : A) (he : IsIdempotentElem e), e ∉ Subalgebra.center F A →
        ∀ (v : Subalgebra.centralizer F (Set.singleton e)), (v : A) = y →
        ∀ (μ : Measure (offDiagonalCorner F e)) [μ.IsAddHaarMeasure] (d : Aˣ),
          (∫ z : offDiagonalCorner F e,
            f (conjugationHomeomorph (d * (upperCornerUnit F he z)⁻¹) (v : A)) ∂μ) = 0) →
      ∀ (H : Subgroup Aˣ) [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
        [SecondCountableTopology H], (H : Set Aˣ) ⊆ K →
      ∀ (ν : Measure H) [IsFiniteMeasure ν] [ν.IsMulRightInvariant],
      ∀ r : ℝ, 0 < r → (∀ u : Aˣ, ‖(u : A) - 1‖ ≤ r → u ∈ H) →
      ∀ (π : Fˣ), 1 < ‖(π : F)‖ →
      ∀ (D : ℕ) (n : I → ℤ) (c : Aˣ),
        C * ‖(π : F)‖ ^ (-(D : ℤ)) * (‖(c : A)‖ * ‖((c⁻¹ : Aˣ) : A)‖) ≤
          ‖adjointEta F y‖ * r →
        let a := idempotentScalarUnits F hp (fun i => π ^ n i)
        (∫ k : H, f (conjugationHomeomorph (c * a * (k : Aˣ)) y) ∂ν) ≠ 0 →
        ∃ z ∈ Subgroup.center Aˣ, ∃ m : I → ℤ,
          (∀ i, 0 ≤ m i ∧ m i ≤ (Fintype.card I * D : ℕ)) ∧
          a = z * idempotentScalarUnits F hp (fun i => π ^ m i)

theorem cartanGapCancellation : CartanGapCancellationStatement F hp := by
  classical
  intro Y hY f
  let e (s : Finset I) := ∑ i ∈ s, p i
  have he (s : Finset I) : IsIdempotentElem (e s) := hp.toOrthogonalIdempotents.isIdempotentElem_sum
  choose U hU hOne hGauss using fun s : Finset I =>
    idempotentGaussCancellation F (A := A) (e := e s) (he s)
  refine ⟨⋂ s, U s, isOpen_iInter_of_finite hU, mem_iInter.mpr hOne, ?_⟩
  intro K hK hKU
  have hKU' (s : Finset I) : K ⊆ U s := fun k hk => mem_iInter.mp (hKU hk) s
  let Levi (s : Finset I) := Subalgebra.centralizer F (Set.singleton (e s))
  let V (s : Finset I) : Set (Levi s) := (Subtype.val : Levi s → A) ⁻¹' Y
  have hV (s : Finset I) : IsCompact (V s) := by
    have hClosed : IsClosed (Levi s : Set A) := by
      have hEq : (Levi s : Set A) = {a | e s * a = a * e s} :=
        Set.ext fun _ => mem_centralizer_singleton_iff F
      rw [hEq]
      exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    exact hClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hY
  obtain ⟨B, hB, hContract⟩ := cartanScalarContraction F hp
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  choose Cs hCs hCancel using fun s => hGauss s K hK (hKU' s) (V s) (hV s) f B hB0
  let M := 1 + ∑ s : Finset I, Cs s
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => zero_le_one.trans (hCs s))
  have hMCs (s : Finset I) : Cs s ≤ M :=
    (Finset.single_le_sum (fun t _ => zero_le_one.trans (hCs t)) (Finset.mem_univ s)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨M * B, one_le_mul_of_one_le_of_one_le hM hB, ?_⟩
  intro y hy hyReg hpy hCusp H _ _ _ _ hHK ν _ _ r hr hBall π hπ D n c hSmall a hNZ
  rcases cartanExponentCutoff F hp π n D with ⟨s, hne, hGap⟩ | hBound
  · exfalso
    let decay := ‖(π : F)‖ ^ (-(D : ℤ))
    have hDecayNonneg : 0 ≤ decay := zpow_nonneg (norm_nonneg _) _
    have hDecayLeOne : decay ≤ 1 := by
      have h := zpow_le_zpow_right₀ hπ.le (show -(D : ℤ) ≤ 0 by omega)
      simpa only [zpow_zero] using h
    let t (i : I) := π ^ n i
    have hRat (i : I) (hi : i ∈ s) (j : I) (hj : j ∉ s) :
        ‖((((t i)⁻¹ * t j : Fˣ) : F))‖ ≤ decay := by
      change ‖((((π ^ n i)⁻¹ * π ^ n j : Fˣ) : F))‖ ≤ decay
      rw [← zpow_neg, ← zpow_add, Units.val_zpow_eq_zpow_val, norm_zpow]
      have h := hGap i hi j hj
      exact zpow_le_zpow_right₀ hπ.le (by omega)
    obtain ⟨hUpper, hLower⟩ := hContract s t decay hDecayNonneg hRat
    have hyComm : Commute (e s) y := Commute.sum_left s p y fun i _ => hpy i
    let v : Levi s := ⟨y, (mem_centralizer_singleton_iff F).2 hyComm⟩
    let Uc := offDiagonalCorner F (e s)
    have : ProperSpace Uc := FiniteDimensional.proper F Uc
    let μ : Measure Uc := Measure.addHaar
    have : μ.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure Uc).IsAddHaarMeasure
    let j := Units.map (Levi s).val.toMonoidHom
    obtain ⟨av, ha⟩ := idempotentScalarUnits_mem_levi F hp s t
    have ha' : j av = a := ha
    have hUp (z : Uc) : ‖upperCornerConj F av z‖ ≤ B * decay * ‖z‖ := by
      change ‖conjugationLinearEquiv F (j av)⁻¹ (z : A)‖ ≤ B * decay * ‖z‖
      rw [ha']
      exact hUpper z
    have hLo (z : offDiagonalCorner F (1 - e s)) :
        ‖conjugationLinearEquiv F (j av) (z : A)‖ ≤ B * ‖z‖ := by
      rw [ha']
      exact (hLower z).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hB0 hDecayLeOne) (norm_nonneg _))
    have hBall' (z : Uc) (hz : z ∈ closedBall (0 : Uc) r) :
        (upperCornerUnit F (he s) z)⁻¹ ∈ H := by
      apply hBall
      change ‖(1 - (z : A)) - 1‖ ≤ r
      rw [sub_right_comm, sub_self, zero_sub, norm_neg]
      exact mem_closedBall_zero_iff.mp hz
    have hSmall' : Cs s * (B * decay) * (‖(c : A)‖ * ‖((c⁻¹ : Aˣ) : A)‖) ≤
        ‖adjointEta F (v : A)‖ * r := by
      calc
        _ ≤ M * (B * decay) * (‖(c : A)‖ * ‖((c⁻¹ : Aˣ) : A)‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hMCs s) (by positivity))
            (by positivity)
        _ = M * B * decay * (‖(c : A)‖ * ‖((c⁻¹ : Aˣ) : A)‖) := by ring
        _ ≤ _ := hSmall
    have hZero := hCancel s v hy hyReg H hHK ν μ c av r (B * decay) hr (by positivity)
      hBall' hUp hLo hSmall' (hCusp (e s) (he s) hne v rfl μ)
    apply hNZ
    rwa [ha'] at hZero
  · exact hBound

end Langlands.HarmonicAnalysis.UnitConjugation
